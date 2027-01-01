{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37S, the theorems about the client with queues. For any `force` with `force x f ≡ f x`, any pace, policy, budget, parts of the credit and looks:
--
-- * its state is CA37D's (`same-state`). So it pays the same questions in the same order, and what was proved of CA37D holds here too:
--   nothing is paid twice, and in a rotation no region gets more than one probe ahead;
-- * after each part its queues say what CA37D reads from the whole ledger of that time (`always-well`).
--
-- `Published` has the limits.
module CA37S.Right where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA13H.Language using (Var)
open import CA15C.Finite using (size)
open import CA29D.Forest using (Family ; at)
import CA29D.OfBlocks as D
open import CA30E.Grow using (each ; same)
open import CA30R.Ledger using (Ledger ; Limits)
open import CA30R.Spend using (pair ; triple)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_)
open import CA31P.Hints using (Hints)
open import CA31R.Splits using (onward-ledger)
open import CA31R.Tight using (Step)
open import CA32D.Many using (Choice)
open import CA32E.Ready using (module Zeros)
open import CA32R.Combined using (many-bounds)
open import CA33F.Tail using (Known ; ledger ; Asked ; plain ; wanted ; question ; worth ; in-round)
open import CA34K.Once using (Each)
open import CA32P.Escape using (other-orders)
open import CA35K.Paid using (ledger-given)
open import CA35S.Probes using (Look ; told ; probe)
open import CA35S.Triples using (look-for)
open import CA36D.Regions using (regions ; as-family)
open import CA36S.Kept using (is-in ; has-all)
open import CA36S.Right using (Answer-to)
open import CA36S.Writes using (all-orders-elsewhere)
open import CA37D.Client using (module Regional)
open import CA37D.Own using (back-asked ; same-self)
open import CA37D.Turns hiding (turn)
open import CA37H.Paced using (Pace ; waiting ; passing ; Force)
open import CA37H.Right using (Lawful)
open import CA37S.Client
open import CA37S.Queues
open import CA37S.Stay

private variable
  A : Set
  j n : Nat

------------------------------------------------------------------------
-- 1. One solve

module Alike (force : Force) (law : Lawful force) (which : {m : Nat} → Choice m) (policy : Policy) (last : Known n → List (Asked n)) {X : Set} (meet : X → X → X) (number : X → Nat) (xs : Family X n) (ns : Family Nat n) (steps : List Step) (period : Maybe Nat) where
  open Queueing force which policy last meet number xs ns steps period
  private
    asks-of = worth ns
    limited = λ (t : Known _) → many-bounds which ns (ledger t)
    rounds  = in-round which 0 ns
    look-by = ask-by-region which policy ns
    the-queues = all-queues which ns

  fresh-queues : State → List (Queue n)
  fresh-queues s = the-queues (its-known s) (places (place s))

  -- The next question is the one that CA37D finds.
  one-is : (s : State) → one s (fresh-queues s) ≡ spend 1 s
  one-is (state (waiting _ _ _ _ _ _ _ _) _ _ _ _) = refl
  one-is (state (done t k) p b l ps)                = by b (meets k)
    where
    by : (b : Nat) (d : Bool) → one-probe t k p b l ps (the-queues t (places p)) d ≡ probes 0 t k p b l ps d
    by b       true  = refl
    by zero    false = refl
    by (suc b) false = on (look-by t p) (chosen policy ns t p (the-queues t (places p))) (chosen-right which policy ns t p)
      where
      on : (w : Look (worth ns) (Turns n) (All-done which policy ns) t) (c : Chosen n) → Chooses which policy ns t p w c → probe-with t k p b l ps c ≡ probed-with 0 t k p b l ps w
      on (told _)      nobody     _             = refl
      on (probe _ _ _) (this _ _) (refl , refl) = refl
      on (told _)      (this _ _) ()
      on (probe _ _ _) nobody     ()

  learn-answers : (t : Known n) (q : Asked n) → Answer-to (question q) (ledger t) (ledger (learn t q))
  learn-answers t (plain (pair a b))     = _ , refl
  learn-answers t (plain (triple a b c)) = _ , ((a , b , c) ∷ []) , refl , λ ms h → h , tt
  learn-answers t (wanted _ _ a b c)     = _ , ((a , b , c) ∷ []) , refl , λ ms h → h , tt

  keep-answers : (t : Known n) (q : Asked n) → Answer-to (question q) (ledger t) (ledger (keep t q))
  keep-answers t (plain (pair a b))     = _ , refl
  keep-answers t (plain (triple a b c)) = _ , ((a , b , c) ∷ other-orders a b c) , refl , λ ms h → all-orders-elsewhere ms a b c h
  keep-answers t q@(wanted _ _ a b c)   = learn-answers t q

  -- The client's own questions leave the certificate where it stands. A probe is a question of the certificate.
  data Move (s : State) (q : Asked n) (new : State) : Set where
    by-client : place new ≡ place s → probed new ≡ probed s → Move s q new
    by-probe  : (o : worth ns (its-known s) q ≡ true) → look-by (its-known s) (place s) ≡ probe q o (place new) → probed new ≡ suc (probed s) → Move s q new

  data Solved (s : State) (r : State × Nat) : Set where
    paid-one : (q : Asked n) → snd r ≡ 0 → paid (fst r) ≡ q ∷ paid s → worth ns (its-known s) q ≡ true → Answer-to (question q) (ledger (its-known s)) (ledger (its-known (fst r))) →
               Move s q (fst r) → ((a : Nat) → spend (suc a) s ≡ spend a (fst r)) → Solved s r
    ended    : snd r ≡ 1 → fst r ≡ s → ((a : Nat) → spend (suc a) s ≡ (s , suc a)) → Solved s r

  one-solve : (s : State) → Solved s (spend 1 s)
  one-solve (state (waiting t k d q qs rs u o) p b m ps) =
    paid-one q refl refl o (subst (λ l → Answer-to (question q) (ledger t) (ledger l)) (sym (onward-ledger asks-of limited rounds last period learn rs qs (learn t q) k d u)) (learn-answers t q)) (by-client refl refl) (λ a → refl)
  one-solve (state (done t k) p b m ps) = by b (meets k) (λ a → refl)
    where
    S : Nat → State
    S b = state (done t k) p b m ps
    looked : (b : Nat) (l : Look asks-of _ _ t) → look-by t p ≡ l → ((a : Nat) → spend (suc a) (S (suc b)) ≡ probed-with a t k p b m ps l) → Solved (S (suc b)) (probed-with 0 t k p b m ps l)
    looked b (told _)       _ e = ended refl refl e
    looked b (probe q o p′) f e = paid-one q refl refl o (subst (λ l → Answer-to (question q) (ledger t) (ledger l)) (sym (ledger-given asks-of limited rounds last period learn keep (keep t q) (done t k))) (keep-answers t q))
      (by-probe o f refl) e
    by : (b : Nat) (d : Bool) → ((a : Nat) → spend (suc a) (S b) ≡ probes a t k p b m ps d) → Solved (S b) (probes 0 t k p b m ps d)
    by b       true  e = ended refl refl e
    by zero    false e = ended refl refl e
    by (suc b) false e = looked b (look-by t p) refl e

  ----------------------------------------------------------------------
  -- 2. Whose places change

  private
    Changes : Turns n → List (Region n) → Chosen n → Set
    Changes s gs nobody      = ⊤
    Changes s gs (this q s′) = (places s′ ≡ places s) ⊎ Σ (Region n) λ g → (g ∈ gs) × ((has-all g (question q) ≡ true) × Σ _ λ p → places s′ ≡ remember g p (places s))

    within-self : (g : Region n) (i : Var (size g)) → is-in g (at (as-family g) i) ≡ true
    within-self (a ∷ g) (inl _) = cong (λ c → choose c true (is-in g a)) (same-self a)
    within-self (a ∷ g) (inr i) = by (same (at (as-family g) i) a)
      where
      by : (c : Bool) → choose c true (is-in g (at (as-family g) i)) ≡ true
      by true  = refl
      by false = within-self g i

    has-its-own : (g : Region n) (q : Asked (size g)) → has-all g (question (back-asked (as-family g) q)) ≡ true
    has-its-own g = by
      where
      two : {a b : Bool} → a ≡ true → b ≡ true → choose a b false ≡ true
      two refl refl = refl
      three : {a b c : Bool} → a ≡ true → b ≡ true → c ≡ true → choose a (choose b c false) false ≡ true
      three refl refl refl = refl
      by : (q : Asked (size g)) → has-all g (question (back-asked (as-family g) q)) ≡ true
      by (plain (pair a b))     = two (within-self g a) (within-self g b)
      by (plain (triple a b c)) = three (within-self g a) (within-self g b) (within-self g c)
      by (wanted _ _ a b c)     = three (within-self g a) (within-self g b) (within-self g c)

    changes-first : (s : Turns n) (gs : List (Region n)) (ws : List (Queue n)) → Each (λ w → members w ∈ gs) ws → Changes s gs (first-open s ws)
    changes-first s gs []                              _        = tt
    changes-first s gs (queue g _ nothing-open ∷ ws) (_ , I) = changes-first s gs ws I
    changes-first s gs (queue g _ (next q p) ∷ ws)   (i , _) = inr (g , i , has-its-own g q , p , refl)

    each-mapped : (f : Region n → Queue n) → ((g : Region n) → members (f g) ≡ g) → (gs hs : List (Region n)) → ((g : Region n) → g ∈ gs → g ∈ hs) → Each (λ w → members w ∈ hs) (map-list f gs)
    each-mapped f e []       hs h = tt
    each-mapped f e (g ∷ gs) hs h = subst (_∈ hs) (sym (e g)) (h g (inl refl)) , each-mapped f e gs hs λ k i → h k (inr i)

    changes-whole : (s : Turns n) (t : Known n) (gs : List (Region n)) → Changes s gs (in-the-whole policy ns t s)
    changes-whole s t gs with look-for ns t (whole s)
    ... | told _      = tt
    ... | probe _ _ _ = inl refl

  changes : (t : Known n) (s : Turns n) → Changes s (regions (ledger t)) (chosen policy ns t s (the-queues t (places s)))
  changes t s = by (regions (ledger t)) (regions (ledger t)) (λ _ i → i)
    where
    new = new-queue which ns t (places s)
    by : (gs hs : List (Region n)) → ((g : Region n) → g ∈ gs → g ∈ hs) → Changes s hs (chosen policy ns t s (map-list new gs))
    by []               hs h = changes-whole s t hs
    by (_ ∷ [])         hs h = changes-whole s t hs
    by gs@(_ ∷ _ ∷ _) hs h = changes-first s hs (ranked-queues policy s (map-list new gs)) (each-in-order (λ w → rank policy (booked s) (members w)) (map-list new gs) (each-mapped new (λ _ → refl) gs hs h))

  places-stay : (t : Known n) (s s′ : Turns n) (q : Asked n) (o : worth ns t q ≡ true) → look-by t s ≡ probe q o s′ → (g : Region n) → g ∈ regions (ledger t) → has-all g (question q) ≡ false → place-of g (places s′) ≡ place-of g (places s)
  places-stay t s s′ q o e g i h = by (chosen policy ns t s (the-queues t (places s))) (subst (λ w → Chooses which policy ns t s w (chosen policy ns t s (the-queues t (places s)))) e (chosen-right which policy ns t s)) (changes t s)
    where
    differ : {b : Bool} → b ≡ true → b ≡ false → ⊥
    differ refl ()
    by : (c : Chosen n) → Chooses which policy ns t s (probe q o s′) c → Changes s (regions (ledger t)) c → place-of g (places s′) ≡ place-of g (places s)
    by nobody     ()
    by (this _ _) (refl , refl) (inl f)                       = cong (place-of g) f
    by (this _ _) (refl , refl) (inr (k , j , a , p , f)) = trans (cong (place-of g) f) (place-stays k p g other (no-meeting (ledger t) k g j i other) (places s))
      where
      other : g ≡ k → ⊥
      other m = differ a (subst (λ g → has-all g (question q) ≡ false) m h)

  ----------------------------------------------------------------------
  -- 3. The queues stay right.

  Well : Queued → Set
  Well (queued s ws) = ws ≡ fresh-queues s

  newest-right : (s new : State) (q : Asked n) → paid new ≡ q ∷ paid s → Answer-to (question q) (ledger (its-known s)) (ledger (its-known new)) → Move s q new → newest s new (paid new) (fresh-queues s) ≡ fresh-queues new
  newest-right s new q p a m = trans (cong (λ qs → newest s new qs (fresh-queues s)) p) (renewed-right which ns (its-known s) (its-known new) (places (place s)) (places (place new)) (question q) a (by m))
    where
    by : Move s q new → (g : Region n) → g ∈ regions (ledger (its-known s)) → has-all g (question q) ≡ false → place-of g (places (place new)) ≡ place-of g (places (place s))
    by (by-client e _)  g _ _ = cong (λ s → place-of g (places s)) e
    by (by-probe o e _) g i h = places-stay (its-known s) (place s) (place new) q o e g i h

  private
    turn-is : {B : Set} (see : Running → B) (p : Pace) (w : Queued) (k : Pace → Queued → Running) (z : B) → ((p : Pace) → see (k p w) ≡ z) → see (turn p w k) ≡ z
    turn-is see waiting               w              k z e = e waiting
    turn-is see (passing (suc m) i d) w              k z e = e (passing m i d)
    turn-is see (passing zero    i d) (queued s ws) k z e = trans (cong see (law _ _)) (e _)

  -- The client, its queues and the credit that is left are what CA37D has, with fresh queues.
  with-fresh : State × Nat → Queued × Nat
  with-fresh (s , left) = queued s (fresh-queues s) , left

  run-is : (a : Nat) (p : Pace) (s : State) → without-pace (run a p (queued s (fresh-queues s))) ≡ with-fresh (spend a s)
  run-is zero    p s = refl
  run-is (suc a) p s = trans (cong (λ r → without-pace (behind a p s (fresh-queues s) r)) (one-is s)) (by (spend 1 s) (one-solve s))
    where
    by : (r : State × Nat) → Solved s r → without-pace (behind a p s (fresh-queues s) r) ≡ with-fresh (spend (suc a) s)
    by (new , _) (paid-one q refl f _ g m e) = turn-is without-pace p _ (run a) _ λ p → trans (cong (λ ws → without-pace (run a p (queued new ws))) (newest-right s new q f g m))
      (trans (run-is a p new) (cong with-fresh (sym (e a))))
    by (_ , _)   (ended refl refl e)         = cong with-fresh (sym (e a))

  -- Like CA37D's client at this state. A record, since Agda would otherwise compare the queues of both sides each time.
  record As-fresh (w : State × Nat) (r : Running) : Set where
    constructor as-fresh
    field
      is-so : without-pace r ≡ with-fresh w
  open As-fresh public

  more-is : (a : Nat) (w : State × Nat) (p : Pace) (q : Queued) (left : Nat) → As-fresh w (running p q left) → As-fresh (spend-more a w) (run (left + a) p q)
  more-is a (s , left) p q _ (as-fresh e) = as-fresh (trans (cong (λ v → without-pace (run (snd v + a) p (fst v))) e) (run-is (left + a) p s))

  run-after : (as : List Nat) (w : State × Nat) (r : Running) (k : Limits) → As-fresh w r → As-fresh (spend-all as w) (its-run (publish-all as (publishing r k)))
  run-after []       w r                  k e = e
  run-after (a ∷ as) w (running p q left) k e = by (run (left + a) p q) (more-is a w p q left e)
    where
    by : (r : Running) → As-fresh (spend-more a w) r → As-fresh (spend-all (a ∷ as) w) (its-run (publish-all as (look k r)))
    by r@(running _ _ _) f = run-after as (spend-more a w) r _ f

  module _ (pace : Pace) (zs : Hints n) (b : Nat) where

    -- After any parts of the credit: CA37D's state, its credit left, and the queues that it would read then
    same-run : (as : List Nat) → As-fresh (spend-all as (opening zs b , 0)) (its-run (publish-all as (begin-publishing pace zs b)))
    same-run as = run-after as (opening zs b , 0) (running pace (begin-queued zs b) 0) _ (as-fresh refl)

    same-state : (as : List Nat) → its-state (fst (without-pace (its-run (publish-all as (begin-publishing pace zs b))))) ≡ fst (spend-all as (opening zs b , 0))
    same-state as = cong (λ w → its-state (fst w)) (is-so (same-run as))

    always-well : (as : List Nat) → Well (fst (without-pace (its-run (publish-all as (begin-publishing pace zs b)))))
    always-well as = well (is-so (same-run as))
      where
      well : {v : Queued × Nat} {w : State × Nat} → v ≡ with-fresh w → Well (fst v)
      well {w = w} e = subst (λ v → Well (fst v)) (sym e) refl
