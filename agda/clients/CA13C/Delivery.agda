{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13C: a client of CA11F's machine that goes on and takes answers out, in any
-- order and as often as it likes. What it was given, what waits in the state and what
-- is still to be searched are together the answers of the one bounded search. The
-- status has two parts of the same kind. Nothing here is added to the machine.
module CA13C.Delivery where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine
open import CA11F.Meaning hiding (after)
open import CA11F.Work

private variable
  A : Set

------------------------------------------------------------------------
-- What a client does. Each operation is applied to the state that the one before it
-- returned, so in a trace no state is used twice.

data Op : Set where
  go   : Nat → Op       -- at most that many transitions
  take : Op             -- collect

Trace : Set
Trace = List Op

emptied : State A → State A
emptied σ = snd (collect σ)

after : Trace → State A → State A
after []         σ = σ
after (go q ∷ τ) σ = after τ (resume q σ)
after (take ∷ τ) σ = after τ (emptied σ)

-- One list for each `take`, also when it is empty.
releases : Trace → State A → List (List A)
releases []         σ = []
releases (go q ∷ τ) σ = releases τ (resume q σ)
releases (take ∷ τ) σ = fst (collect σ) ∷ releases τ (emptied σ)

flat : List (List A) → List A
flat []         = []
flat (xs ∷ xss) = xs ++ flat xss

delivered : Trace → State A → List A
delivered τ σ = flat (releases τ σ)

-- The transitions that a trace allows.
spent : Trace → Nat
spent []         = zero
spent (go q ∷ τ) = q + spent τ
spent (take ∷ τ) = spent τ

after-++ : (τ ρ : Trace) (σ : State A) → after (τ ++ ρ) σ ≡ after ρ (after τ σ)
after-++ []         ρ σ = refl
after-++ (go q ∷ τ) ρ σ = after-++ τ ρ (resume q σ)
after-++ (take ∷ τ) ρ σ = after-++ τ ρ (emptied σ)

------------------------------------------------------------------------
-- The answers

-- `⟦_⟧` is CA11F's meaning of a state: what is in it, and what its pending items will yield.
account : (τ : Trace) (σ : State A) → delivered τ σ ++ answers ⟦ after τ σ ⟧ ≡ answers ⟦ σ ⟧
account []         σ = refl
account (go q ∷ τ) σ = trans (account τ (resume q σ)) (cong answers (resume-means q σ))
account (take ∷ τ) σ =
  trans (++-assoc (fst (collect σ)) (delivered τ (emptied σ)) _)
        (trans (cong (fst (collect σ) ++_) (account τ (emptied σ))) (cong answers (collect-means σ)))

-- In three parts: given out, waiting in the state, and still to be searched.
three-parts : (τ : Trace) (σ : State A)
            → delivered τ σ ++ (so-far (after τ σ) ++ answers (rest (frontier (after τ σ)))) ≡ answers ⟦ σ ⟧
three-parts τ σ = trans (cong (delivered τ σ ++_) (prefix (after τ σ))) (account τ σ)

from-the-start : (τ : Trace) (n : Nat) (δ : Decisions) (t : Tree A) → let σ = after τ (start n δ t) in
                 delivered τ (start n δ t) ++ (so-far σ ++ answers (rest (frontier σ))) ≡ answers (search n δ t)
from-the-start τ n δ t = trans (three-parts τ (start n δ t)) (cong answers (start-means n δ t))

------------------------------------------------------------------------
-- The status. What a run adds to it doesn't depend on what was seen before.

private
  seen-apart  : (q : Nat) (vs : List A) (s : Status) (k : List (Item A)) → seen (resume q (state vs s k)) ≡ both s (seen (resume q (state [] exhausted k)))
  seen-after  : (q : Nat) (vs ws : List A) (s : Status) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
              → seen (resume q (advance vs s n δ t k)) ≡ both s (seen (resume q (advance ws exhausted n δ t k)))
  seen-afterC : (d : Maybe Bool) (q : Nat) (vs ws : List A) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
              → seen (resume q (advanceC d vs s n δ i l r k)) ≡ both s (seen (resume q (advanceC d ws exhausted n δ i l r k)))
  seen-again  : (q : Nat) (vs ws : List A) (s : Status) (k : List (Item A)) → seen (resume q (state vs s k)) ≡ both s (seen (resume q (state ws exhausted k)))
  seen-again q vs ws s k = trans (seen-apart q vs s k) (cong (both s) (sym (seen-apart q ws exhausted k)))
  seen-apart zero    vs s k                  = sym (both-exhaustedʳ s)
  seen-apart (suc q) vs s []                 = sym (both-exhaustedʳ s)
  seen-apart (suc q) vs s (item n δ t ∷ k)   = seen-after q vs [] s n δ t k
  seen-after q vs ws s n δ (ret v)        k = seen-again q (v ∷ vs) (v ∷ ws) s k
  seen-after q vs ws s n δ (choice i l r) k = seen-afterC (decided i δ) q vs ws s n δ i l r k
  seen-after q vs ws s n δ fail           k = seen-again q vs ws s k
  seen-afterC (just false) q vs ws s n       δ i l r k = seen-again q vs ws s _
  seen-afterC (just true)  q vs ws s n       δ i l r k = seen-again q vs ws s _
  seen-afterC nothing      q vs ws s zero    δ i l r k =
    trans (seen-apart q vs cut k) (sym (trans (cong (both s) (seen-apart q ws cut k)) (both-cut s (seen (resume q (state [] exhausted k))))))
  seen-afterC nothing      q vs ws s (suc n) δ i l r k = seen-again q vs ws s _

-- The status of the work that the trace itself did: that of each run, started with
-- nothing seen. Taking answers out adds none.
processed : Trace → State A → Status
processed []         σ = exhausted
processed (go q ∷ τ) σ = both (seen (resume q (state [] exhausted (frontier σ)))) (processed τ (resume q σ))
processed (take ∷ τ) σ = processed τ (emptied σ)

outstanding : State A → Status
outstanding σ = status (rest (frontier σ))

seen-is : (τ : Trace) (σ : State A) → seen (after τ σ) ≡ both (seen σ) (processed τ σ)
seen-is []         σ = sym (both-exhaustedʳ (seen σ))
seen-is (go q ∷ τ) σ =
  trans (seen-is τ (resume q σ))
        (trans (cong (λ s → both s (processed τ (resume q σ))) (seen-apart q (latest σ) (seen σ) (frontier σ))) (both-assoc (seen σ) _ _))
seen-is (take ∷ τ) σ = seen-is τ (emptied σ)

status-kept : (τ : Trace) (σ : State A) → status ⟦ after τ σ ⟧ ≡ status ⟦ σ ⟧
status-kept []         σ = refl
status-kept (go q ∷ τ) σ = trans (status-kept τ (resume q σ)) (cong status (resume-means q σ))
status-kept (take ∷ τ) σ = status-kept τ (emptied σ)

status-parts : (τ : Trace) (n : Nat) (δ : Decisions) (t : Tree A)
             → both (processed τ (start n δ t)) (outstanding (after τ (start n δ t))) ≡ status (search n δ t)
status-parts τ n δ t =
  trans (cong (λ s → both s (outstanding (after τ (start n δ t)))) (sym (seen-is τ (start n δ t))))
        (trans (status-kept τ (start n δ t)) (cong status (start-means n δ t)))

------------------------------------------------------------------------
-- How far a trace gets: what is pending depends on the sum of its quotas alone

private
  blind  : (q : Nat) (vs ws : List A) (s : Status) (k : List (Item A)) → emptied (resume q (state vs s k)) ≡ emptied (resume q (state ws s k))
  blindC : (d : Maybe Bool) (q : Nat) (vs ws : List A) (s : Status) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
         → emptied (resume q (advanceC d vs s n δ i l r k)) ≡ emptied (resume q (advanceC d ws s n δ i l r k))
  blind zero    vs ws s k                               = refl
  blind (suc q) vs ws s []                              = refl
  blind (suc q) vs ws s (item n δ (ret v) ∷ k)          = blind q (v ∷ vs) (v ∷ ws) s k
  blind (suc q) vs ws s (item n δ (choice i l r) ∷ k)   = blindC (decided i δ) q vs ws s n δ i l r k
  blind (suc q) vs ws s (item n δ fail ∷ k)             = blind q vs ws s k
  blindC (just false) q vs ws s n       δ i l r k = blind q vs ws s _
  blindC (just true)  q vs ws s n       δ i l r k = blind q vs ws s _
  blindC nothing      q vs ws s zero    δ i l r k = blind q vs ws cut k
  blindC nothing      q vs ws s (suc n) δ i l r k = blind q vs ws s _

by-sum : (τ : Trace) (σ : State A) → emptied (after τ σ) ≡ emptied (resume (spent τ) σ)
by-sum []         σ = refl
by-sum (go q ∷ τ) σ = trans (by-sum τ (resume q σ)) (cong emptied (resume-+ q (spent τ) σ))
by-sum (take ∷ τ) σ = trans (by-sum τ (emptied σ)) (blind (spent τ) [] (latest σ) (seen σ) (frontier σ))

private
  same-work : (τ : Trace) (σ : State A) → work (after τ σ) ≡ work (resume (spent τ) σ)
  same-work τ σ = cong work (by-sum τ σ)

-- CA11F's `work` is the exact number of transitions that are left. So the work is
-- done exactly when the quotas add up to it.
done : (τ : Trace) (σ : State A) → work σ ≤ spent τ → Drained (after τ σ)
done τ σ p = no-work (after τ σ) (trans (same-work τ σ) (drained-no-work (resume (spent τ) σ) (drains (spent τ) σ p)))

done-only : (τ : Trace) (σ : State A) → Drained (after τ σ) → work σ ≤ spent τ
done-only τ σ d = drains-only (spent τ) σ (no-work (resume (spent τ) σ) (trans (sym (same-work τ σ)) (drained-no-work (after τ σ) d)))

------------------------------------------------------------------------
-- The end: nothing is pending, and nothing waits in the state

Settled : State A → Set
Settled σ = Drained σ × (latest σ ≡ [])

-- Then everything was given out, and the status is the search's.
settled-all : (τ : Trace) (σ : State A) → Settled (after τ σ) → delivered τ σ ≡ answers ⟦ σ ⟧
settled-all τ σ s = trans (sym (++-[] (delivered τ σ))) (trans (cong (delivered τ σ ++_) (sym (none (after τ σ) s))) (account τ σ))
  where
  none : (σ : State _) → Settled σ → answers ⟦ σ ⟧ ≡ []
  none σ (d , e) = trans (cong answers (drained-means σ d)) (cong (λ vs → onto vs []) e)

settled-status : (τ : Trace) (σ : State A) → Settled (after τ σ) → seen (after τ σ) ≡ status ⟦ σ ⟧
settled-status τ σ (d , _) = trans (cong status (sym (drained-means (after τ σ) d))) (status-kept τ σ)

settled-search : (τ : Trace) (n : Nat) (δ : Decisions) (t : Tree A) → Settled (after τ (start n δ t))
               → outcome (delivered τ (start n δ t)) (seen (after τ (start n δ t))) ≡ search n δ t
settled-search τ n δ t s = pair (trans (settled-all τ (start n δ t) s) (cong answers (start-means n δ t)))
                                (trans (settled-status τ (start n δ t) s) (cong status (start-means n δ t)))
  where
  pair : {o : Outcome _} {xs : List _} {p : Status} → xs ≡ answers o → p ≡ status o → outcome xs p ≡ o
  pair refl refl = refl

-- A last run with enough quota, and a last collection. Whatever was done before.
closing : Nat → Trace
closing q = go q ∷ take ∷ []

closed : (τ : Trace) (q : Nat) (σ : State A) → work (after τ σ) ≤ q → Settled (after (τ ++ closing q) σ)
closed τ q σ p = subst Settled (sym (after-++ τ (closing q) σ)) (bare (resume q (after τ σ)) (drains q (after τ σ) p) , refl)
  where
  bare : (σ : State _) → Drained σ → Drained (emptied σ)
  bare (state _ _ []) d = tt

-- After the end each further release is the empty list, and nothing changes.
Silent : List (List A) → Set
Silent []              = ⊤
Silent ([] ∷ xss)      = Silent xss
Silent ((_ ∷ _) ∷ xss) = ⊥

silent : (τ : Trace) (σ : State A) → Settled σ → Silent (releases τ σ) × (after τ σ ≡ σ)
silent []               σ                   s          = tt , refl
silent (go zero ∷ τ)    σ                   s          = silent τ σ s
silent (go (suc q) ∷ τ) (state vs s [])     e          = silent τ (state vs s []) e
silent (go (suc q) ∷ τ) (state vs s (_ ∷ _)) (() , _)
silent (take ∷ τ)       (state [] s k)      e          = silent τ (state [] s k) e
silent (take ∷ τ)       (state (_ ∷ _) s k) (_ , ())

-- Two collections with nothing between them: the second one gives nothing.
second-empty : (τ : Trace) (σ : State A) → releases (take ∷ take ∷ τ) σ ≡ fst (collect σ) ∷ [] ∷ releases τ (emptied σ)
second-empty τ σ = refl

------------------------------------------------------------------------
-- Progress. A schedule of quotas, with a collection after each.

rounds : Nat → (Nat → Nat) → Trace
rounds zero    f = []
rounds (suc m) f = go (f zero) ∷ take ∷ rounds m (λ i → f (suc i))

private
  ends-empty : (m : Nat) (f : Nat → Nat) (σ : State A) → latest (after (rounds (suc m) f) σ) ≡ []
  ends-empty zero    f σ = refl
  ends-empty (suc m) f σ = ends-empty m (λ i → f (suc i)) (emptied (resume (f zero) σ))

  counted : (m : Nat) (f : Nat → Nat) → ((i : Nat) → 1 ≤ f i) → m ≤ spent (rounds m f)
  counted zero    f p = tt
  counted (suc m) f p = +-mono 1 m (f zero) _ (p zero) (counted m (λ i → f (suc i)) (λ i → p (suc i)))

-- The assumption: some number of rounds has quotas that add up to the work.
Reaches : (Nat → Nat) → Nat → Set
Reaches f w = Σ Nat λ m → w ≤ spent (rounds (suc m) f)

reaches-settles : (f : Nat → Nat) (σ : State A) → ((m , _) : Reaches f (work σ)) → Settled (after (rounds (suc m) f) σ)
reaches-settles f σ (m , p) = done (rounds (suc m) f) σ p , ends-empty m f σ

-- It is needed too, and holds when no quota is zero.
settles-reaches : (f : Nat → Nat) (σ : State A) (m : Nat) → Settled (after (rounds (suc m) f) σ) → Reaches f (work σ)
settles-reaches f σ m (d , _) = m , done-only (rounds (suc m) f) σ d

positive-reaches : (f : Nat → Nat) → ((i : Nat) → 1 ≤ f i) → (w : Nat) → Reaches f w
positive-reaches f p w = w , ≤-trans w (suc w) _ (≤-suc w w (≤-refl w)) (counted (suc w) f p)

-- With quota zero for ever, a search that was only started stays as it was.
idle : (m : Nat) (n : Nat) (δ : Decisions) (t : Tree A) → after (rounds m (λ _ → zero)) (start n δ t) ≡ start n δ t
idle zero    n δ t = refl
idle (suc m) n δ t = idle m n δ t

idle-forever : (m : Nat) (n : Nat) (δ : Decisions) (t : Tree A) → Drained (after (rounds m (λ _ → zero)) (start n δ t)) → ⊥
idle-forever m n δ t d = subst Drained (idle m n δ t) d

------------------------------------------------------------------------
-- A client that decides as it goes, by what it was given and by the phase. Its
-- operations form a trace too, so all that is said of traces holds for it.

Policy : Set → Set
Policy A = List (List A) → Phase → Op

play : Nat → Policy A → List (List A) → State A → List (List A) × State A
playᴼ : Op → Nat → Policy A → List (List A) → State A → List (List A) × State A
play zero    f h σ = [] , σ
play (suc m) f h σ = playᴼ (f h (phase σ)) m f h σ
playᴼ (go q) m f h σ = play m f h (resume q σ)
playᴼ take   m f h σ = let xss , ρ = play m f (h ++ (fst (collect σ) ∷ [])) (emptied σ) in fst (collect σ) ∷ xss , ρ

chosen  : Nat → Policy A → List (List A) → State A → Trace
chosenᴼ : Op → Nat → Policy A → List (List A) → State A → Trace
chosen zero    f h σ = []
chosen (suc m) f h σ = chosenᴼ (f h (phase σ)) m f h σ
chosenᴼ (go q) m f h σ = go q ∷ chosen m f h (resume q σ)
chosenᴼ take   m f h σ = take ∷ chosen m f (h ++ (fst (collect σ) ∷ [])) (emptied σ)

played  : (m : Nat) (f : Policy A) (h : List (List A)) (σ : State A)
        → play m f h σ ≡ (releases (chosen m f h σ) σ , after (chosen m f h σ) σ)
playedᴼ : (o : Op) (m : Nat) (f : Policy A) (h : List (List A)) (σ : State A)
        → playᴼ o m f h σ ≡ (releases (chosenᴼ o m f h σ) σ , after (chosenᴼ o m f h σ) σ)
played zero    f h σ = refl
played (suc m) f h σ = playedᴼ (f h (phase σ)) m f h σ
playedᴼ (go q) m f h σ = played m f h (resume q σ)
playedᴼ take   m f h σ = cong (λ { (xss , ρ) → fst (collect σ) ∷ xss , ρ }) (played m f (h ++ (fst (collect σ) ∷ [])) (emptied σ))

------------------------------------------------------------------------
-- What goes wrong when a state is used twice

-- The client takes the answers, and then goes on from the state that it had before.
replayed : Trace → State A → List A
replayed τ σ = fst (collect σ) ++ delivered τ σ

-- At the end it has the first answers once more than the search has them.
replay-adds : (τ : Trace) (σ : State A) → Settled (after τ σ) → replayed τ σ ≡ so-far σ ++ answers ⟦ σ ⟧
replay-adds τ σ s = cong (so-far σ ++_) (settled-all τ σ s)

-- That is right only when there was nothing to take.
replay-right : (τ : Trace) (σ : State A) → Settled (after τ σ) → replayed τ σ ≡ answers ⟦ σ ⟧ → so-far σ ≡ []
replay-right τ σ s e = nothing-before (so-far σ) (answers ⟦ σ ⟧) (trans (sym (replay-adds τ σ s)) e)
  where
  length-++ : (xs ys : List _) → length (xs ++ ys) ≡ length xs + length ys
  length-++ []       ys = refl
  length-++ (_ ∷ xs) ys = cong suc (length-++ xs ys)
  not-more : (a b : Nat) → suc a + b ≡ b → ⊥
  not-more a zero    ()
  not-more a (suc b) e = not-more a b (trans (sym (+-suc a b)) (cong pred e))
    where
    +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
    +-suc zero    b = refl
    +-suc (suc a) b = cong suc (+-suc a b)
    pred : Nat → Nat
    pred zero    = zero
    pred (suc n) = n
  nothing-before : (xs ys : List _) → xs ++ ys ≡ ys → xs ≡ []
  nothing-before []       ys e = refl
  nothing-before (x ∷ xs) ys e = ⊥-elim (not-more (length xs) (length ys) (trans (sym (length-++ (x ∷ xs) ys)) (cong length e)))

-- Two clients of one state: each is given everything that it still holds.
shared : (τ ρ : Trace) (σ : State A) → Settled (after τ σ) → Settled (after ρ σ) → delivered τ σ ++ delivered ρ σ ≡ answers ⟦ σ ⟧ ++ answers ⟦ σ ⟧
shared τ ρ σ s u = trans (cong (_++ delivered ρ σ) (settled-all τ σ s)) (cong (answers ⟦ σ ⟧ ++_) (settled-all ρ σ u))
