{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33O, the theorems, for every equation, fuel, start, number of commands, and every policy.
--
--   `accounts`      whoever answers, and however often a page is refused: the rows that were given out are
--                   those of one page as long as the realised grants in all, no realised grant is 0, all
--                   commands are accounted for, and the end is right (`Rightly`);
--   `realises`      the transcript, without its refusals, is that of CA32O's reader with right pages for the
--                   list of the realised grants;
--   `gets-further`  a page that passes moves the next number on by at least one, and so
--   `few-pass`      no more pages pass than rows were left, whatever the commands are;
--   `gets-all`      with right answers, a policy that gives no 0 after a page that passed, and as many
--                   commands as rows are left, all rows are given out;
--   `for-ever`      a policy that insists uses all commands, however many there are, if every page is
--                   refused. So nothing but the commands ends it;
--   `none-ever-is`  if the search has ended and no row is left, all solutions were given out, and with more
--                   fuel there is none either. If it was cut, that isn't said (`CA33O.Controls.more-later`);
--   `from-the-start` a new sequence begins right.
module CA33O.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Status ; Outcome ; answers ; status ; cut ; exhausted ; _≤_ ; ≤-refl)
open import CA13D.Arithmetic using (+-assoc ; +-zero ; _≤ᵇ_ ; Means ; tested)
open import CA13D.Draws using (request ; request-status ; ended)
open import CA13D.General using (size ; covered ; payments)
open import CA13D.Threshold using (solutions)
open import CA19J.Runs using (≤-trans ; +-suc)
open import CA25M.Updates using (skip)
open import CA29O.Page
open import CA29O.Right using (module Pages)
open import CA31O.Sequence
open import CA31O.Right
open import CA32O.Right using (Positive ; count)
import CA32O.Schedule as Listed
open import CA33O.Adaptive

private
  variable
    A : Set

  ++-assoc : (us vs ws : List A) → (us ++ vs) ++ ws ≡ us ++ (vs ++ ws)
  ++-assoc []       vs ws = refl
  ++-assoc (u ∷ us) vs ws = cong (u ∷_) (++-assoc us vs ws)

  ++-[] : (vs : List A) → vs ++ [] ≡ vs
  ++-[] []       = refl
  ++-[] (v ∷ vs) = cong (v ∷_) (++-[] vs)

  none-of-none : (vs : List A) → any vs ≡ true → size vs ≤ 0 → ⊥
  none-of-none (v ∷ vs) e ()

  no : {B : Set} → true ≡ false → B
  no ()

next-in : So-far → Nat
next-in (so-far _ next _ _) = next

module Adapted (p t b c fuel : Nat) (o : Outcome Row) (is : o ≡ request (suc p) t b c fuel) (start : Nat) where
  open Sequences p t b c fuel o is start
  open Pages p t b c fuel o is

  private
    right : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → h ≡ right-page (said m) n
    right m n h = accepted-page (next-to m) n h

    goes-to : (m n : Nat) (h : Page) → verdict (next-question (said m) n) h ≡ nothing → (further (said m) n h ≡ said (m + n)) × (rows-to m ++ rows-of h ≡ rows-to (m + n))
    goes-to m n h e = trans (cong (further (said m) n) i) (said-further m n) , trans (cong (λ h → rows-to m ++ rows-of h) i) (rows-further m n)
      where i = right m n h e

    -- What holds of all transcripts, if it holds of each end and is kept by each command.
    always : (policy : Policy) (answer : Answerer) (P : (m k : Nat) → Last → Taken → Set)
           → ((m k : Nat) (l : Last) → more-after m ≡ false → P m k l (no-more-rows (said m) k))
           → ((m k : Nat) (l : Last) → more-after m ≡ true → policy l ≡ 0 → P m k l (no-grant (said m) k l))
           → ((m n : Nat) (l : Last) → more-after m ≡ true → P m 0 l (no-command (said m) (suc n) l))
           → ((m n k : Nat) (l : Last) (r : Refusal) (x : Taken) → more-after m ≡ true → P m k (refused r (suc n) (page-in-last l)) x → P m (suc k) l (r to suc n again x))
           → ((m n k : Nat) (l : Last) (h : Page) (x : Taken) → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing → P (m + suc n) k (passed h) x → P m (suc k) l (rows-of h for suc n then x))
           → (k m : Nat) (l : Last) → P m k l (run policy answer k l (said m))
    always policy answer P at-end at-zero at-most after-no after-yes = go
      where
      go : (k m : Nat) (l : Last) → P m k l (run policy answer k l (said m))
      go k m l = more? (more-after m) refl
        where
        granted : (n : Nat) → policy l ≡ n → more-after m ≡ true → P m k l (run-by policy answer n k l (said m))
        granted zero    i e = at-zero m k l e i
        granted (suc n) i e = with-commands k
          where
          with-commands : (k : Nat) → P m k l (run-by policy answer (suc n) k l (said m))
          with-commands zero    = at-most m n l e
          with-commands (suc k) = checked (verdict (next-question (said m) (suc n)) h) refl
            where
            h = answer k (next-question (said m) (suc n))
            checked : (v : Maybe Refusal) → verdict (next-question (said m) (suc n)) h ≡ v → P m (suc k) l (run-with policy answer v n k l (said m) h)
            checked (just r) j = after-no m n k l r _ e (go k m (refused r (suc n) (page-in-last l)))
            checked nothing  j = after-yes m n k l h _ e j (subst (λ s → P (m + suc n) k (passed h) (run policy answer k (passed h) s)) (sym (fst (goes-to m (suc n) h j))) (go k (m + suc n) (passed h)))
        more? : (d : Bool) → more-after m ≡ d → P m k l (run-if policy answer d k l (said m))
        more? false e = at-end m k l e
        more? true  e = granted (policy l) refl e

  --------------------------------------------------------------------
  -- Whoever answers

  -- Why it ends, after pages with m rows in all
  Rightly : Policy → Nat → Taken → Set
  Rightly policy m (_ for _ then x)   = Rightly policy m x
  Rightly policy m (_ to _ again x)   = Rightly policy m x
  Rightly policy m (no-more-rows _ _) = (more-after m ≡ false) × (rows-to m ≡ skip start (answers o))
  Rightly policy m (no-grant _ _ l)   = (more-after m ≡ true) × (policy l ≡ 0)
  Rightly policy m (no-command _ _ _) = more-after m ≡ true

  record Accounts (policy : Policy) (m k : Nat) (x : Taken) : Set where
    field
      positive : Positive (realised x)
      commands : count (realised x) + (refusals x + unspent x) ≡ k
      rows     : rows-to m ++ given x ≡ rows-to (m + sum (realised x))
      so       : reached x ≡ said (m + sum (realised x))
      rightly  : Rightly policy (m + sum (realised x)) x

  private
    at-once : (policy : Policy) (m k : Nat) (x : Taken) → realised x ≡ [] → refusals x + unspent x ≡ k → given x ≡ [] → reached x ≡ said m → Rightly policy m x → Accounts policy m k x
    at-once policy m k x r c g s w = record
      { positive = subst Positive (sym r) tt ; commands = trans (cong (λ ns → count ns + (refusals x + unspent x)) r) c
      ; rows = trans (cong (rows-to m ++_) g) (trans (++-[] (rows-to m)) (cong rows-to there)) ; so = trans s (cong said there) ; rightly = subst (λ m → Rightly policy m x) there w }
      where
      there : m ≡ m + sum (realised x)
      there = trans (sym (+-zero m)) (cong (λ ns → m + sum ns) (sym r))

  accounts : (policy : Policy) (answer : Answerer) (k m : Nat) (l : Last) → Accounts policy m k (run policy answer k l (said m))
  accounts policy answer = always policy answer (λ m k _ → Accounts policy m k)
    (λ m k l e → at-once policy m k _ refl refl refl refl (e , all-rows m e))
    (λ m k l e i → at-once policy m k _ refl refl refl refl (e , i))
    (λ m n l e → at-once policy m 0 _ refl refl refl refl e)
    (λ m n k l r x e a → let open Accounts a in record { positive = positive ; commands = trans (+-suc (count (realised x)) (refusals x + unspent x)) (cong suc commands) ; rows = rows ; so = so ; rightly = rightly })
    one-page
    where
    one-page : (m n k : Nat) (l : Last) (h : Page) (x : Taken) → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing → Accounts policy (m + suc n) k x → Accounts policy m (suc k) (rows-of h for suc n then x)
    one-page m n k l h x e j a = record
      { positive = positive ; commands = cong suc commands
      ; rows = trans (sym (++-assoc (rows-to m) (rows-of h) (given x))) (trans (cong (_++ given x) (snd (goes-to m (suc n) h j))) (trans rows (cong rows-to there)))
      ; so = trans so (cong said there) ; rightly = subst (λ m → Rightly policy m x) there rightly }
      where
      open Accounts a
      there : (m + suc n) + sum (realised x) ≡ m + (suc n + sum (realised x))
      there = +-assoc m (suc n) (sum (realised x))

  --------------------------------------------------------------------
  -- As a list of grants

  realises : (policy : Policy) (answer : Answerer) (k m : Nat) (l : Last) → let x = run policy answer k l (said m) in
             Listed.along honest (realised x) (said m) ≡ as-listed x
  realises policy answer = always policy answer (λ m k l x → Listed.along honest (realised x) (said m) ≡ as-listed x)
    (λ m k l e → cong (λ d → Listed.along-if honest d [] (said m)) e)
    (λ m k l e i → cong (λ d → Listed.along-if honest d [] (said m)) e)
    (λ m n l e → cong (λ d → Listed.along-if honest d [] (said m)) e)
    (λ m n k l r x e a → a)
    one-page
    where
    one-page : (m n k : Nat) (l : Last) (h : Page) (x : Taken) → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing
             → Listed.along honest (realised x) (said (m + suc n)) ≡ as-listed x → Listed.along honest (suc n ∷ realised x) (said m) ≡ (rows-of h Listed.then as-listed x)
    one-page m n k l h x e j a = trans (cong (λ d → Listed.along-if honest d (suc n ∷ realised x) (said m)) e)
      (trans (cong (λ v → Listed.along-with honest v n (realised x) (said m) r) (page-accepted (next-to m) (suc n)))
        (trans (cong (λ s → rows-of r Listed.then Listed.along honest (realised x) s) (said-further m (suc n)))
          (trans (cong (rows-of r Listed.then_) a) (cong (λ h → rows-of h Listed.then as-listed x) (sym (right m (suc n) h j))))))
      where r = right-page (said m) (suc n)

  --------------------------------------------------------------------
  -- Progress, and what ends it

  -- One page: what comes after it begins further on.
  gets-further : (m n : Nat) (h : Page) → more-after m ≡ true → verdict (next-question (said m) (suc n)) h ≡ nothing → suc (next-in (said m)) ≤ next-in (further (said m) (suc n) h)
  gets-further m n h e j = subst (λ s → suc (next-to m) ≤ next-in s) (sym (fst (goes-to m (suc n) h j))) (moves-on m n e)

  few-pass : (policy : Policy) (answer : Answerer) (k m : Nat) (l : Last) → count (realised (run policy answer k l (said m))) ≤ size (left m)
  few-pass policy answer = always policy answer (λ m k l x → count (realised x) ≤ size (left m)) (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ _ _ _ _ a → a)
    λ m n k l h x e j a → ≤-trans (suc (count (realised x))) (suc (size (left (m + suc n)))) (size (left m)) a (fewer-left m n e)

  -- With right answers no page is refused, and a policy is only asked about pages that passed.
  gets-all : (policy : Policy) (answer : Answerer) → ((g : Page) → 1 ≤ policy (passed g)) → ((k : Nat) (q : Question) → answer k q ≡ honest q)
               → (k m : Nat) (g : Page) → size (left m) ≤ k → let x = run policy answer k (passed g) (said m) in (rows-to m ++ given x ≡ skip start (answers o)) × (refusals x ≡ 0)
  gets-all policy answer some honestly = go
    where
    All : Nat → Taken → Set
    All m x = (rows-to m ++ given x ≡ skip start (answers o)) × (refusals x ≡ 0)
    go : (k m : Nat) (g : Page) → size (left m) ≤ k → All m (run policy answer k (passed g) (said m))
    go k m g p = more? (more-after m) refl
      where
      granted : (n : Nat) → 1 ≤ n → more-after m ≡ true → All m (run-by policy answer n k (passed g) (said m))
      granted zero    () e
      granted (suc n) s e = with-commands k p
        where
        with-commands : (k : Nat) → size (left m) ≤ k → All m (run-by policy answer (suc n) k (passed g) (said m))
        with-commands zero    p = ⊥-elim (none-of-none (left m) e p)
        with-commands (suc k) p = subst (λ v → All m (run-with policy answer v n k (passed g) (said m) h)) (sym j)
          ( trans (sym (++-assoc (rows-to m) (rows-of h) (given x))) (trans (cong (_++ given x) (snd (goes-to m (suc n) h j))) (fst rest)) , snd rest)
          where
          q = next-question (said m) (suc n)
          h = answer k q
          j : verdict q h ≡ nothing
          j = trans (cong (verdict q) (honestly k q)) (page-accepted (next-to m) (suc n))
          x = run policy answer k (passed h) (further (said m) (suc n) h)
          rest : All (m + suc n) x
          rest = subst (λ s → All (m + suc n) (run policy answer k (passed h) s)) (sym (fst (goes-to m (suc n) h j)))
            (go k (m + suc n) h (≤-trans (suc (size (left (m + suc n)))) (size (left m)) (suc k) (fewer-left m n e) p))
      more? : (d : Bool) → more-after m ≡ d → All m (run-if policy answer d k (passed g) (said m))
      more? false e = trans (++-[] (rows-to m)) (all-rows m e) , refl
      more? true  e = granted (policy (passed g)) (some g) e

  for-ever : (policy : Policy) (answer : Answerer) → ((l : Last) → 1 ≤ policy l) → ((k n : Nat) (s : So-far) → Σ Refusal λ r → verdict (next-question s (suc n)) (answer k (next-question s (suc n))) ≡ just r)
           → (k m : Nat) (l : Last) → more-after m ≡ true → let x = run policy answer k l (said m) in (refusals x ≡ k) × ((given x ≡ []) × (reached x ≡ said m))
  for-ever policy answer some never = go
    where
    Stuck : Nat → Nat → Taken → Set
    Stuck m k x = (refusals x ≡ k) × ((given x ≡ []) × (reached x ≡ said m))
    go : (k m : Nat) (l : Last) → more-after m ≡ true → Stuck m k (run policy answer k l (said m))
    go k m l e = subst (λ d → Stuck m k (run-if policy answer d k l (said m))) (sym e) (granted (policy l) (some l))
      where
      granted : (n : Nat) → 1 ≤ n → Stuck m k (run-by policy answer n k l (said m))
      granted zero    ()
      granted (suc n) s = with-commands k
        where
        with-commands : (k : Nat) → Stuck m k (run-by policy answer (suc n) k l (said m))
        with-commands zero    = refl , (refl , refl)
        with-commands (suc k) = subst (λ v → Stuck m (suc k) (run-with policy answer v n k l (said m) (answer k (next-question (said m) (suc n))))) (sym (snd (never k n (said m))))
          (cong suc (fst rest) , snd rest)
          where rest = go k m (refused (fst (never k n (said m))) (suc n) (page-in-last l)) e

  --------------------------------------------------------------------
  -- The end of the rows, and the end of the search

  -- All rows that there are, whatever the fuel is
  every : List Row
  every = payments (suc p) t (solutions (suc p) t b c)

  private
    ended-is : (d : Bool) → ended d ≡ exhausted → d ≡ true
    ended-is true  e = refl
    ended-is false ()

    has-ended : status o ≡ exhausted → b + c ≤ fuel
    has-ended e = subst (Means (b + c) fuel) (ended-is ((b + c) ≤ᵇ fuel) (trans (sym (trans (cong status is) (request-status (suc p) t b c fuel))) e)) (tested (b + c) fuel)

    standing-is : (d : Bool) (e : Status) (q : Question) (n : Nat) → standing (so-far q n d e) ≡ none-ever → (d ≡ false) × (e ≡ exhausted)
    standing-is true  e         q n ()
    standing-is false cut       q n ()
    standing-is false exhausted q n i = refl , refl

  none-ever-is : (m : Nat) → standing (said m) ≡ none-ever → (rows-to m ≡ skip start every) × ((fuel′ : Nat) → fuel ≤ fuel′ → answers (request (suc p) t b c fuel′) ≡ every)
  none-ever-is m e = trans (all-rows m (fst i)) (cong (skip start) (trans (cong answers is) (with-fuel fuel (≤-refl fuel)))) , with-fuel
    where
    i = standing-is (more-after m) (status o) _ _ e
    with-fuel : (fuel′ : Nat) → fuel ≤ fuel′ → answers (request (suc p) t b c fuel′) ≡ every
    with-fuel fuel′ l = cong answers (covered (suc p) t b c fuel′ (≤-trans (b + c) fuel fuel′ (has-ended (snd i)) l))

  --------------------------------------------------------------------
  -- At the start

  from-the-start : (policy : Policy) (answer : Answerer) (k : Nat) (x : Taken) → from-zero policy answer p t b c fuel start k ≡ begun x → Accounts policy 0 k x
  from-the-start policy answer k x = by (verdict (asks p t b c fuel start 0) g) refl
    where
    g = answer k (asks p t b c fuel start 0)
    the-rows : Begun → Taken
    the-rows (begun x)     = x
    the-rows (not-begun _) = x
    by : (v : Maybe Refusal) → verdict (asks p t b c fuel start 0) g ≡ v → begun-if policy answer v k g ≡ begun x → Accounts policy 0 k x
    by nothing  e i = subst (Accounts policy 0 k) (trans (cong (λ s → run policy answer k (passed g) (without-rows s)) (sym (accepted-page start 0 g e))) (cong the-rows i)) (accounts policy answer k 0 (passed g))
    by (just _) e ()
