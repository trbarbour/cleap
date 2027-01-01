{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA38G, CA37G's walk with a tag on each member. It is the landed walk itself, for members that are pairs of a block and a tag. Without the tags each
-- step is the step of the walk before (`bare-step`), and a budget does, finds and pays the same (`bare-go`). So what is proved about the tags is true of
-- the program that runs without them.
--   `log` lists what a budget pays for: for each solve the choice of blocks and the number of tuples that was found, 0 for a solve that found nothing.
module CA38G.Labelled where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import CA13D.Arithmetic using (_≤ᵇ_ ; choose)
open import CA15C.Finite using (size)
open import CA37G.Walk
open import CA38G.Labels
open import CA38G.Steps

module Tagged {X : Set} (meet : X → X → Maybe (X × Nat)) where

  with-tag : Tag → Maybe (X × Nat) → Maybe ((X × Tag) × Nat)
  with-tag t nothing        = nothing
  with-tag t (just (x , n)) = just ((x , t) , n)

  tagged-meet : X × Tag → X × Tag → Maybe ((X × Tag) × Nat)
  tagged-meet (x , p) (y , q) = with-tag (join-tags p q) (meet x y)

  module P = Walk meet
  module T = Walk tagged-meet

  tag-of : T.Member → Tag
  tag-of ((x , t) , n) = t

  -- What a solve leaves is known by both choices.
  tag-is-joined : (a m c : T.Member) → tagged-meet (fst a) (fst m) ≡ just c → tag-of c ≡ join-tags (tag-of a) (tag-of m)
  tag-is-joined a m c e = trans (sym (cong tag-or e)) (always (meet (fst (fst a)) (fst (fst m))))
    where
    t = join-tags (tag-of a) (tag-of m)
    tag-or : Maybe T.Member → Tag
    tag-or nothing  = t
    tag-or (just m) = tag-of m
    always : (r : Maybe (X × Nat)) → tag-or (with-tag t r) ≡ t
    always nothing  = refl
    always (just _) = refl

  ------------------------------------------------------------------------
  -- 1. What is paid for

  choice-of : T.Member → T.Member → Choice
  choice-of a m = both (made (tag-of a)) (made (tag-of m))

  amount : Maybe T.Member → Nat
  amount nothing  = 0
  amount (just c) = snd c

  Entry : Set
  Entry = Choice × Nat

  -- The solve that comes next
  entry : T.Open → Entry
  entry (T.meeting s a m ms d rest) = choice-of a m , amount (tagged-meet (fst a) (fst m))
  entry (T.within s a W rest)       = entry W

  open Steps tagged-meet entry public

  ------------------------------------------------------------------------
  -- 2. Without the tags

  bare : T.Member → P.Member
  bare ((x , t) , n) = x , n

  bares : List T.Member → List P.Member
  bares []       = []
  bares (m ∷ ms) = bare m ∷ bares ms

  bare-open : T.Open → P.Open
  bare-open (T.meeting s a m ms d rest) = P.meeting s (bare a) (bare m) (bares ms) (bares d) (bares rest)
  bare-open (T.within s a W rest)       = P.within s (bare a) (bare-open W) (bares rest)

  bare-work : T.Work → P.Work
  bare-work (T.done s)  = P.done s
  bare-work (T.still W) = P.still (bare-open W)

  private
    module B = Steps meet (λ _ → tt)

  bare-one : T.Solved-one → P.Solved-one
  bare-one (T.solved-one e V) = P.solved-one e (bare-work V)

  bare-state : T.State → P.State
  bare-state (T.state W l h p e) = P.state (bare-work W) l h p e

  bare-next : (s : Nat) (ms : List T.Member) → bare-work (T.next s ms) ≡ P.next s (bares ms)
  bare-next s []           = refl
  bare-next s (a ∷ [])     = refl
  bare-next s (a ∷ m ∷ ms) = refl

  bare-wrap : (s : Nat) (a : T.Member) (W : T.Work) (rest : List T.Member) → bare-work (T.wrap s a W rest) ≡ P.wrap s (bare a) (bare-work W) (bares rest)
  bare-wrap s a (T.done k)  rest = bare-next _ rest
  bare-wrap s a (T.still W) rest = refl

  bare-onward : (s : Nat) (a : T.Member) (ms d rest : List T.Member) → bare-work (T.onward s a ms d rest) ≡ P.onward s (bare a) (bares ms) (bares d) (bares rest)
  bare-onward s a []       d rest = trans (bare-wrap s a (T.next 0 d) rest) (cong (λ W → P.wrap s (bare a) W (bares rest)) (bare-next 0 d))
  bare-onward s a (m ∷ ms) d rest = refl

  private
    bare-choose : (b : Bool) {V W : T.Work} {V′ W′ : P.Work} → bare-work V ≡ V′ → bare-work W ≡ W′ → bare-work (choose b V W) ≡ choose b V′ W′
    bare-choose true  p q = p
    bare-choose false p q = q

  bare-step : (W : T.Open) → bare-one (T.step W) ≡ P.step (bare-open W)
  bare-step (T.meeting s a@((x , p) , n) ((y , q) , k) ms d rest) with meet x y
  ... | nothing      = cong (P.solved-one 1) (bare-onward s a ms d rest)
  ... | just (z , c) = cong (P.solved-one 0) (bare-choose (n ≤ᵇ c) (bare-next s rest) (bare-onward s a ms (((z , join-tags p q) , c) ∷ d) rest))
  bare-step (T.within s a W rest) = trans (cong bare-one (step-within s a W rest))
    (trans (bare-wrapped (T.step W)) (trans (cong (λ r → B.wrapped s (bare a) r (bares rest)) (bare-step W)) (sym (B.step-within s (bare a) (bare-open W) (bares rest)))))
    where
    bare-wrapped : (r : T.Solved-one) → bare-one (wrapped s a r rest) ≡ B.wrapped s (bare a) (bare-one r) (bares rest)
    bare-wrapped (T.solved-one e V) = cong (P.solved-one e) (bare-wrap s a V rest)

  ------------------------------------------------------------------------
  -- 3. The limits and the budgets without the tags

  bare-most : (ms : List T.Member) → T.most ms ≡ P.most (bares ms)
  bare-most []       = refl
  bare-most (m ∷ ms) rewrite bare-most ms = refl

  bare-total : (ms : List T.Member) → T.total ms ≡ P.total (bares ms)
  bare-total []       = refl
  bare-total (m ∷ ms) rewrite bare-total ms = refl

  bare-low : (W : T.Open) → T.low-of W ≡ P.low-of (bare-open W)
  bare-high : (W : T.Open) → T.high-of W ≡ P.high-of (bare-open W)
  bare-low (T.meeting s a m ms d rest) rewrite bare-most rest = refl
  bare-low (T.within s a W rest)       rewrite bare-most rest | bare-high W = refl
  bare-high (T.meeting s a m ms d rest) rewrite bare-most d | bare-total rest = refl
  bare-high (T.within s a W rest)       rewrite bare-low W | bare-total rest = refl

  bare-look : (W : T.Work) (l h p e : Nat) → bare-state (T.look W l h p e) ≡ P.look (bare-work W) l h p e
  bare-look (T.done s)  l h p e = refl
  bare-look (T.still W) l h p e rewrite bare-low W | bare-high W = refl

  bare-go : (g : Nat) (W : T.Work) (l h p e : Nat) → bare-state (T.go g W l h p e) ≡ P.go g (bare-work W) l h p e
  bare-go zero    W           l h p e = bare-look W l h p e
  bare-go (suc g) (T.done s)  l h p e = refl
  bare-go (suc g) (T.still W) l h p e = trans (cong bare-state (go-still g W l h p e))
    (trans (on (T.step W)) (trans (cong (λ r → B.go-on g r l h p e) (bare-step W)) (sym (B.go-still g (bare-open W) l h p e))))
    where
    on : (r : T.Solved-one) → bare-state (go-on g r l h p e) ≡ B.go-on g (bare-one r) l h p e
    on (T.solved-one x V) = bare-go g V l h (suc p) (x + e)

  -- So a budget pays as many solves without the tags as the log has entries.
  bare-paid : (g : Nat) (W : T.Work) (l h p e : Nat) → P.paid (P.go g (bare-work W) l h p e) ≡ size (log g W) + p
  bare-paid g W l h p e = trans (cong P.paid (sym (bare-go g W l h p e))) (log-paid g W l h p e)
