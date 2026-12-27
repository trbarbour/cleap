{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27S, the result: the generated `2x + 3y = t` of step CA26L, in both draw orders,
-- answered from one prepared line under any list of grants. For every target, both bounds,
-- every first fuel and every list, the client's rows and the status are what the generated
-- search returns for the sum.
module CA27S.Generated where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (Outcome; outcome; answers; Status; status; _≤_)
open import CA13D.Arithmetic
open import CA13D.Draws using (ended)
open import CA24G.Price using (price)
open import CA24G.Runs using (sift; within; backwards)
open import CA25L.Draws using (Lists; one-list; Solves₂; request₂)
open import CA25L.Enumerate using (line₂; module Coins)
open import CA25L.Right using (line₂-lists)
open import CA26L.Model using (turn)
open import CA26L.Query using (Form; small-first; large-first; bindings-only; result)
open import CA26L.Right using (Pays; payments; payments-to; payments-from; payments-ordered; answers-are; status-is; turned-answers; turned-status; bindings-same)
open import CA26S.Line using (Found; none; found; prepare; listed; pieces; update; Update; behind; merge)
open import CA26S.Right using (listed-right; answers-right)
open import CA26S.Updates using (update-right)
open import CA27S.State
open import CA27S.Right using (both; follow-right; rows-up; rows-down; ++-nothing)

------------------------------------------------------------------------
-- The generated answers come from the prepared line.

private
  -- CA26L writes 2 * x, and CA25L x * 2.
  to-coins : (t b c : Nat) (v : Nat × Nat) → Pays t b c v → Solves₂ 1 2 t b c v
  to-coins t b c (x , y) (l , k , s) = l , k , trans (sums (turn x 2) (turn y 3)) s
    where
    sums : {a a′ d d′ : Nat} → a ≡ a′ → d ≡ d′ → a + d ≡ a′ + d′
    sums {a′ = a′} {d = d} p q = trans (cong (_+ d) p) (cong (a′ +_) q)

  from-coins : (t b c : Nat) (v : Nat × Nat) → Solves₂ 1 2 t b c v → Pays t b c v
  from-coins t b c (x , y) (l , k , s) = l , k , trans (sym (snd (snd (to-coins (2 * x + 3 * y) b c (x , y) (l , k , refl))))) s

-- One list, made in two ways
payments-line : (t b c : Nat) → payments t b c ≡ line₂ 1 2 t b c
payments-line t b c = one-list 1 2 t b c (payments t b c) (line₂ 1 2 t b c)
  (payments-ordered t b c , (λ v i → to-coins t b c v (payments-to t b c v i)) , λ v s → payments-from t b c v (from-coins t b c v s))
  (line₂-lists 1 2 t b c)

offer-listed : (t b c fuel : Nat) → answers (result small-first t b c fuel) ≡ listed b c fuel (offer-line t b c)
offer-listed t b c fuel = trans (answers-are t b c fuel) (trans (cong (sift (within (price b c) fuel)) (payments-line t b c)) (sym (listed-right 1 2 t b c fuel)))

------------------------------------------------------------------------
-- The state after any list of grants

-- The guard decides which number is drawn first (CA26L).
reading : Form → Reading
reading small-first   = up
reading large-first   = down
reading bindings-only = up

private
  alike : {o : Outcome (Nat × Nat)} {vs : List (Nat × Nat)} {s : Status} → answers o ≡ vs → status o ≡ s → outcome vs s ≡ o
  alike {outcome _ _} refl refl = refl

  upwards : (t b c fuel : Nat) → flat (shown up (offer-line t b c) (holding b c fuel (offer-line t b c))) ≡ answers (result small-first t b c fuel)
  upwards t b c fuel = trans (rows-up b c fuel (offer-line t b c)) (sym (offer-listed t b c fuel))

at-fuel : (form : Form) (t b c fuel : Nat) → outcome (flat (shown (reading form) (offer-line t b c) (holding b c fuel (offer-line t b c)))) (ended ((b + c) ≤ᵇ fuel)) ≡ result form t b c fuel
at-fuel small-first   t b c fuel = alike (sym (upwards t b c fuel)) (status-is t b c fuel)
at-fuel large-first   t b c fuel = alike (sym (trans (rows-down (offer-line t b c) (holding b c fuel (offer-line t b c))) (trans (cong backwards (upwards t b c fuel)) (sym (turned-answers t b c fuel)))))
  (trans (turned-status t b c fuel) (status-is t b c fuel))
at-fuel bindings-only t b c fuel = trans (at-fuel small-first t b c fuel) (sym (bindings-same t b c fuel))

-- What session and client say together
seen : Session × Three Rows → Outcome (Nat × Nat)
seen (s , vs) = outcome (flat vs) (status-of s)

after-grants : (form : Form) (t b c fuel : Nat) (gs : List Nat) → seen (follow (reading form) gs (start (reading form) t b c fuel)) ≡ result form t b c (fuel + total gs)
after-grants form t b c fuel gs = trans (cong seen (follow-right (reading form) gs b c fuel (offer-line t b c))) (at-fuel form t b c (fuel + total gs))

-- The line is never made again: the session keeps the one that it was opened with.
line-kept : (r : Reading) (t b c fuel : Nat) (gs : List Nat) → line (fst (follow r gs (start r t b c fuel))) ≡ offer-line t b c
line-kept r t b c fuel gs = cong (λ p → line (fst p)) (follow-right r gs b c fuel (offer-line t b c))

------------------------------------------------------------------------
-- The same for the two draws of any two worths above 0, a level price among them

any-worths-after : (e m t b c fuel : Nat) (gs : List Nat) → seen (follow up gs (both up b c fuel (prepare e m t b c))) ≡ request₂ e m t b c (fuel + total gs)
any-worths-after e m t b c fuel gs = trans (cong seen (follow-right up gs b c fuel (prepare e m t b c)))
  (trans (cong (λ vs → outcome vs (ended ((b + c) ≤ᵇ (fuel + total gs)))) (rows-up b c (fuel + total gs) (prepare e m t b c))) (sym (answers-right e m t b c (fuel + total gs))))

------------------------------------------------------------------------
-- For 2 and 3 a client may keep one plain list: the price rises, and all that is new goes
-- behind what it has. CA26S's update says so for each prepared line with this slope.

private
  data Rising : Found → Set where
    no-line : Rising none
    by-two  : (x y n : Nat) → Rising (found x y 2 1 n)

  offer-rising : (t b c : Nat) → Rising (offer-line t b c)
  offer-rising t b c = by (Coins.Target.look 1 2 t b c 2 (Coins.Target.top 1 2 t b c))
    where
    by : (r : Maybe Nat) → Rising (CA26S.Line.started 1 2 t b c 2 1 r)
    by nothing  = no-line
    by (just x) = on (Coins.Target.others 1 2 t b c x ≤ᵇ c)
      where
      on : (d : Bool) → Rising (choose d (found x (Coins.Target.others 1 2 t b c x) 2 1 (smaller (quotient x 2) (quotient (c - Coins.Target.others 1 2 t b c x) 1))) none)
      on true  = by-two _ _ _
      on false = no-line

new-rows : Update → Rows
new-rows (behind vs) = vs
new-rows _           = []

only-behind : (t b c old new : Nat) → old ≤ new
            → answers (result small-first t b c old) ++ new-rows (update b c old new (offer-line t b c)) ≡ answers (result small-first t b c new)
only-behind t b c old new l = trans (cong (_++ new-rows (update b c old new (offer-line t b c))) (offer-listed t b c old))
  (trans (by (offer-line t b c) (offer-rising t b c)) (trans (update-right 1 2 t b c old new l) (sym (offer-listed t b c new))))
  where
  by : (f : Found) → Rising f → listed b c old f ++ new-rows (update b c old new f) ≡ merge (update b c old new f) (pieces b c old f)
  by _ no-line        = refl
  by _ (by-two x y n) = refl
