{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16B, what a client sees of CA13B's compressed machine, one operation after
-- another: CA13C's traces, unchanged, over compressed states. At every operation both
-- machines release the same chunk and show the same phase and the same number of
-- pending items, and the states left behind correspond. So the account of CA13C holds:
-- given out, waiting, and still to be searched are together the one bounded search.
module CA16B.Run where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (leaf; searchFrom)
open import CA11C.Agreement using (agrees)
open import CA11F.Machine as L using (Phase; paused; finished)
open import CA11F.Meaning as LM using (++-[])
open import CA11F.Work as LW using ()
open import CA13B.Machine
open import CA13B.Simulation
open import CA13C.Delivery as LD using (Op; go; take; Trace; flat; closing)

private variable
  A : Set

emptied : State A → State A
emptied σ = snd (collect σ)

after : Trace → State A → State A
after []         σ = σ
after (go q ∷ τ) σ = after τ (resume q σ)
after (take ∷ τ) σ = after τ (emptied σ)

-- One chunk for each `take`, also when it is empty.
releases : Trace → State A → List (List A)
releases []         σ = []
releases (go q ∷ τ) σ = releases τ (resume q σ)
releases (take ∷ τ) σ = fst (collect σ) ∷ releases τ (emptied σ)

delivered : Trace → State A → List A
delivered τ σ = flat (releases τ σ)

------------------------------------------------------------------------
-- Everything that is shown, after each operation

record View (A : Set) : Set where
  constructor view
  field
    chunk   : Maybe (List A)        -- `nothing` for a run: there is no release then
    was     : Phase
    waiting : Nat

views : Trace → State A → List (View A)
views []         σ = []
views (go q ∷ τ) σ = view nothing (phase (resume q σ)) (pending (resume q σ)) ∷ views τ (resume q σ)
views (take ∷ τ) σ = view (just (fst (collect σ))) (phase (emptied σ)) (pending (emptied σ)) ∷ views τ (emptied σ)

viewsᴸ : Trace → L.State A → List (View A)
viewsᴸ []         ρ = []
viewsᴸ (go q ∷ τ) ρ = view nothing (L.phase (L.resume q ρ)) (L.pending (L.resume q ρ)) ∷ viewsᴸ τ (L.resume q ρ)
viewsᴸ (take ∷ τ) ρ = view (just (fst (L.collect ρ))) (L.phase (LD.emptied ρ)) (L.pending (LD.emptied ρ)) ∷ viewsᴸ τ (LD.emptied ρ)

private
  two : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  two refl refl = refl

  seen-alike : (c : Maybe (List A)) (σ : State A) (ρ : L.State A) → σ ≈ ρ → view c (phase σ) (pending σ) ≡ view c (L.phase ρ) (L.pending ρ)
  seen-alike c σ ρ e = both-parts (same-phase σ ρ e) (same-pending σ ρ e)
    where
    both-parts : {p p′ : Phase} {n n′ : Nat} → p ≡ p′ → n ≡ n′ → view c p n ≡ view c p′ n′
    both-parts refl refl = refl

emptied-alike : (σ : State A) (ρ : L.State A) → σ ≈ ρ → emptied σ ≈ LD.emptied ρ
emptied-alike σ ρ e = snd (collect-alike σ ρ e)

after-alike : (τ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → after τ σ ≈ LD.after τ ρ
after-alike []         σ ρ e = e
after-alike (go q ∷ τ) σ ρ e = after-alike τ (resume q σ) (L.resume q ρ) (resume-alike q σ ρ e)
after-alike (take ∷ τ) σ ρ e = after-alike τ (emptied σ) (LD.emptied ρ) (emptied-alike σ ρ e)

same-views : (τ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → views τ σ ≡ viewsᴸ τ ρ
same-views []         σ ρ e = refl
same-views (go q ∷ τ) σ ρ e = two (seen-alike nothing _ _ on) (same-views τ _ _ on)
  where on = resume-alike q σ ρ e
same-views (take ∷ τ) σ ρ e =
  two (trans (cong (λ vs → view (just vs) (phase (emptied σ)) (pending (emptied σ))) (same-so-far σ ρ e)) (seen-alike _ _ _ on)) (same-views τ _ _ on)
  where on = emptied-alike σ ρ e

same-releases : (τ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → releases τ σ ≡ LD.releases τ ρ
same-releases []         σ ρ e = refl
same-releases (go q ∷ τ) σ ρ e = same-releases τ (resume q σ) (L.resume q ρ) (resume-alike q σ ρ e)
same-releases (take ∷ τ) σ ρ e = two (same-so-far σ ρ e) (same-releases τ (emptied σ) (LD.emptied ρ) (emptied-alike σ ρ e))

-- A prefix of a trace is a trace, and what comes later changes nothing in it.
after-++ : (τ κ : Trace) (σ : State A) → after (τ ++ κ) σ ≡ after κ (after τ σ)
after-++ []         κ σ = refl
after-++ (go q ∷ τ) κ σ = after-++ τ κ (resume q σ)
after-++ (take ∷ τ) κ σ = after-++ τ κ (emptied σ)

views-++ : (τ κ : Trace) (σ : State A) → views (τ ++ κ) σ ≡ views τ σ ++ views κ (after τ σ)
views-++ []         κ σ = refl
views-++ (go q ∷ τ) κ σ = cong (_ ∷_) (views-++ τ κ (resume q σ))
views-++ (take ∷ τ) κ σ = cong (_ ∷_) (views-++ τ κ (emptied σ))

releases-++ : (τ κ : Trace) (σ : State A) → releases (τ ++ κ) σ ≡ releases τ σ ++ releases κ (after τ σ)
releases-++ []         κ σ = refl
releases-++ (go q ∷ τ) κ σ = releases-++ τ κ (resume q σ)
releases-++ (take ∷ τ) κ σ = cong (_ ∷_) (releases-++ τ κ (emptied σ))

-- From the root of a tree, at every cut of a trace in two.
at-each-prefix : (τ κ : Trace) (n : Nat) (x : Tree A) → let σ = start n leaf x ; ρ = L.start n [] x in
                 (views (τ ++ κ) σ ≡ viewsᴸ τ ρ ++ views κ (after τ σ)) × (after τ σ ≈ LD.after τ ρ)
at-each-prefix τ κ n x =
  trans (views-++ τ κ (start n leaf x)) (cong (_++ views κ (after τ (start n leaf x))) (same-views τ _ _ (opened n x))) , after-alike τ _ _ (opened n x)

------------------------------------------------------------------------
-- The account, with CA11C's own search for what is pending

rest : List (Item A) → Outcome A
rest []               = outcome [] exhausted
rest (item n t x ∷ k) = join (searchFrom n t x) (rest k)

same-rest : (k : List (Item A)) (h : List (L.Item A)) → k ∼ h → rest k ≡ LM.rest h
same-rest []               []                  e                     = refl
same-rest (item n t x ∷ k) (L.item .n δ .x ∷ h) (refl , a , refl , e) = joined (agrees n a x) (same-rest k h e)
  where
  joined : {o o′ p p′ : Outcome _} → o ≡ o′ → p ≡ p′ → join o p ≡ join o′ p′
  joined refl refl = refl

three-parts : (τ : Trace) (n : Nat) (x : Tree A) → let σ = after τ (start n leaf x) in
              delivered τ (start n leaf x) ++ (so-far σ ++ answers (rest (frontier σ))) ≡ answers (search n [] x)
three-parts τ n x =
  trans (cong₃ (cong flat (same-releases τ _ _ (opened n x))) (same-so-far _ _ on) (cong answers (same-rest _ _ (frontier∼ on)))) (LD.from-the-start τ n [] x)
  where
  on = after-alike τ _ _ (opened n x)
  cong₃ : {as as′ bs bs′ cs cs′ : List _} → as ≡ as′ → bs ≡ bs′ → cs ≡ cs′ → as ++ (bs ++ cs) ≡ as′ ++ (bs′ ++ cs′)
  cong₃ refl refl refl = refl

-- What was cut already, and what will be cut in the pending work.
two-statuses : (τ : Trace) (n : Nat) (x : Tree A) → let σ = after τ (start n leaf x) in both (seen σ) (status (rest (frontier σ))) ≡ status (search n [] x)
two-statuses τ n x =
  trans (cong₂ (status≡ on) (cong status (same-rest _ _ (frontier∼ on)))) (trans (LD.status-kept τ (L.start n [] x)) (cong status (LM.start-means n [] x)))
  where
  on = after-alike τ _ _ (opened n x)
  cong₂ : {p p′ q q′ : Status} → p ≡ p′ → q ≡ q′ → both p q ≡ both p′ q′
  cong₂ refl refl = refl

------------------------------------------------------------------------
-- The end: nothing is pending, and nothing waits in the state

Drained : State A → Set
Drained (state _ _ [])      = ⊤
Drained (state _ _ (_ ∷ _)) = ⊥

Settled : State A → Set
Settled σ = Drained σ × (latest σ ≡ [])

to-reference : (σ : State A) (ρ : L.State A) → σ ≈ ρ → Settled σ → LD.Settled ρ
to-reference (state _ _ [])      (L.state _ _ [])      e              (d , r)  = tt , trans (sym (answers≡ e)) r
to-reference (state _ _ [])      (L.state _ _ (_ ∷ _)) (alike _ _ ()) s
to-reference (state _ _ (_ ∷ _)) ρ                     e              (() , _)

from-reference : (σ : State A) (ρ : L.State A) → σ ≈ ρ → LD.Settled ρ → Settled σ
from-reference (state _ _ [])      (L.state _ _ [])      e              (d , r)  = tt , trans (answers≡ e) r
from-reference (state _ _ (_ ∷ _)) (L.state _ _ [])      (alike _ _ ()) s
from-reference σ                   (L.state _ _ (_ ∷ _)) e              (() , _)

settled-search : (τ : Trace) (n : Nat) (x : Tree A) → Settled (after τ (start n leaf x))
               → outcome (delivered τ (start n leaf x)) (seen (after τ (start n leaf x))) ≡ search n [] x
settled-search τ n x s =
  trans (parts (cong flat (same-releases τ _ _ (opened n x))) (status≡ on)) (LD.settled-search τ n [] x (to-reference _ _ on s))
  where
  on = after-alike τ _ _ (opened n x)
  parts : {xs ys : List _} {p q : Status} → xs ≡ ys → p ≡ q → outcome xs p ≡ outcome ys q
  parts refl refl = refl

-- Whatever was done before, a run with quota for the rest of the work and one last
-- release get there. `work` is CA11F's exact count of the transitions that are left.
closed : (τ : Trace) (q n : Nat) (x : Tree A) → LW.work (LD.after τ (L.start n [] x)) ≤ q → Settled (after (τ ++ closing q) (start n leaf x))
closed τ q n x p = from-reference _ _ (after-alike (τ ++ closing q) _ _ (opened n x)) (LD.closed τ q (L.start n [] x) p)
