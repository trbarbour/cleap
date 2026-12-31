{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36L, a client and a queue on another kind of ledger, for any client of CA35K's machine. If everything is read through `view`,
-- and an answer that is written looks through `view` as it does in the first machine, then both do the same: they pay the same
-- questions, keep the same limits and give the same solves back, for all turns.

module CA36L.Follows where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client using (narrower)
open import CA31R.Splits using (bill)
open import CA35K.Beside using (module Two)

module _ {L K Q R : Set} (view : K → L) (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat)
         (solve pay : L → Q → L) (solveᵏ payᵏ : K → Q → K) where

  module A = Two ask bounds questions last period solve pay
  module B = Two (λ s → ask (view s)) (λ s → bounds (view s)) (λ r s → questions r (view s)) (λ s → last (view s)) period solveᵏ payᵏ

  -- What the second machine looks like in the first one
  client-image : B.Client → A.Client
  client-image (B.done s k)                = A.done (view s) k
  client-image (B.waiting s k d q qs rs u o) = A.waiting (view s) k d q qs rs u o

  image : B.State → A.State
  image (B.state c qs ps d w l) = A.state (client-image c) qs ps d w l

  turn-image : B.Turn → A.Turn
  turn-image (B.first a)  = A.first a
  turn-image (B.second a) = A.second a
  turn-image (B.offer rs) = A.offer rs

  turns-image : List B.Turn → List A.Turn
  turns-image []       = []
  turns-image (w ∷ ws) = turn-image w ∷ turns-image ws

  ledger-image : (c : B.Client) → A.ledger-of (client-image c) ≡ view (B.ledger-of c)
  ledger-image (B.done s k)                  = refl
  ledger-image (B.waiting s k d q qs rs u o) = refl

  best-image : (c : B.Client) → A.best (client-image c) ≡ B.best c
  best-image (B.done s k)                  = refl
  best-image (B.waiting s k d q qs rs u o) = refl

  ----------------------------------------------------------------------
  -- 1. The client between two solves

  private
    next-image : {s : K} → B.Next s → A.Next (view s)
    next-image B.none           = A.none
    next-image (B.found q qs o) = A.found q qs o

    search-same : (s : K) (qs : List Q) → next-image (B.search s qs) ≡ A.search (view s) qs
    search-same s []       = refl
    search-same s (q ∷ qs) = by (ask (view s) q) refl
      where
      by : (b : Bool) (o : ask (view s) q ≡ b) → next-image (B.search-if s q qs b o) ≡ A.search-if (view s) q qs b o
      by true  o = refl
      by false o = search-same s qs

  mutual

    next-same : (rs : List R) (s : K) (k : Limits) → client-image (B.next rs s k) ≡ A.next rs (view s) k
    next-same rs s k = next-if-same rs s k (meets k) refl

    next-if-same : (rs : List R) (s : K) (k : Limits) (b : Bool) (u : meets k ≡ b) → client-image (B.next-if rs s k b u) ≡ A.next-if rs (view s) k b u
    next-if-same []       s k true  u = refl
    next-if-same (r ∷ rs) s k true  u = refl
    next-if-same []       s k false u = trans (finished (B.search s (last (view s)))) (cong (A.finish (view s) k u) (search-same s (last (view s))))
      where
      finished : (x : B.Next s) → client-image (B.finish s k u x) ≡ A.finish (view s) k u (next-image x)
      finished B.none           = refl
      finished (B.found q qs o) = refl
    next-if-same (r ∷ rs) s k false u = go-same rs s k period u (questions r (view s))

    go-same : (rs : List R) (s : K) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) (qs : List Q) → client-image (B.go rs s k d u (B.search s qs)) ≡ A.go rs (view s) k d u (A.search (view s) qs)
    go-same rs s k d u qs = trans (gone (B.search s qs)) (cong (A.go rs (view s) k d u) (search-same s qs))
      where
      gone : (x : B.Next s) → client-image (B.go rs s k d u x) ≡ A.go rs (view s) k d u (next-image x)
      gone B.none           = next-same rs s (narrower k (bounds (view s)))
      gone (B.found q qs o) = refl

  check-same : (rs : List R) (qs : List Q) (s : K) (k : Limits) → client-image (B.check rs qs s k) ≡ A.check rs qs (view s) k
  check-same rs qs s k = by (meets k) refl
    where
    by : (b : Bool) (u : meets k ≡ b) → client-image (B.check-if rs qs s k b u) ≡ A.check-if rs qs (view s) k b u
    by true  u = refl
    by false u = go-same rs s k period u qs

  onward-same : (rs : List R) (qs : List Q) (s : K) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → client-image (B.onward rs qs s k d u) ≡ A.onward rs qs (view s) k d u
  onward-same rs qs s k nothing        u = go-same rs s k nothing u qs
  onward-same rs qs s k (just (suc d)) u = go-same rs s k (just d) u qs
  onward-same rs qs s k (just zero)    u = check-same rs qs s (narrower k (bounds (view s)))

  opened-same : (rs : List R) (s : K) → client-image (B.opened rs s) ≡ A.opened rs (view s)
  opened-same rs s = next-same rs s (bounds (view s))

  ----------------------------------------------------------------------
  -- 2. Solves

  module Same (solved : (s : K) (q : Q) → view (solveᵏ s q) ≡ solve (view s) q) (paid-for : (s : K) (q : Q) → view (payᵏ s q) ≡ pay (view s) q) where

    account-image : B.Client × Nat → A.Client × Nat
    account-image (c , a) = client-image c , a

    private
      after-solve : (s : K) (k : Limits) (d : Maybe Nat) (q : Q) (qs : List Q) (rs : List R) (u : meets k ≡ false) →
                    client-image (B.onward rs qs (solveᵏ s q) k d u) ≡ A.onward rs qs (solve (view s) q) k d u
      after-solve s k d q qs rs u = trans (onward-same rs qs (solveᵏ s q) k d u) (cong (λ t → A.onward rs qs t k d u) (solved s q))

    resume-same : (a : Nat) (c : B.Client) → account-image (B.resume a c) ≡ A.resume a (client-image c)
    resume-same zero    (B.done s k)                  = refl
    resume-same (suc a) (B.done s k)                  = refl
    resume-same zero    (B.waiting s k d q qs rs u o) = refl
    resume-same (suc a) (B.waiting s k d q qs rs u o) = trans (resume-same a (B.onward rs qs (solveᵏ s q) k d u)) (cong (A.resume a) (after-solve s k d q qs rs u))

    private
      billᴬ = bill ask bounds questions last period solve
      billᴮ = bill (λ s → ask (view s)) (λ s → bounds (view s)) (λ r s → questions r (view s)) (λ s → last (view s)) period solveᵏ

    bill-same : (a : Nat) (c : B.Client) → billᴮ a c ≡ billᴬ a (client-image c)
    bill-same zero    (B.done s k)                  = refl
    bill-same (suc a) (B.done s k)                  = refl
    bill-same zero    (B.waiting s k d q qs rs u o) = refl
    bill-same (suc a) (B.waiting s k d q qs rs u o) = cong (q ∷_) (trans (bill-same a (B.onward rs qs (solveᵏ s q) k d u)) (cong (billᴬ a) (after-solve s k d q qs rs u)))

    with-ledger-same : (s : K) (c : B.Client) → client-image (B.with-ledger s c) ≡ A.with-ledger (view s) (client-image c)
    with-ledger-same s (B.done _ k)                  = next-same [] s (narrower k (bounds (view s)))
    with-ledger-same s (B.waiting _ k _ q qs rs _ _) = check-same rs (q ∷ qs) s (narrower k (bounds (view s)))

    --------------------------------------------------------------------
    -- 3. The queue

    private
      front-image : {s : K} → B.Front s → A.Front (view s)
      front-image (B.none-left w)       = A.none-left w
      front-image (B.then-pay w q qs o) = A.then-pay w q qs o

      front-same : (s : K) (qs : List Q) → front-image (B.front s qs) ≡ A.front (view s) qs
      front-same s []       = refl
      front-same s (q ∷ qs) = by (ask (view s) q) refl
        where
        dropped : (f : B.Front s) → front-image (B.one-dropped f) ≡ A.one-dropped (front-image f)
        dropped (B.none-left w)       = refl
        dropped (B.then-pay w p ps o) = refl
        by : (b : Bool) (o : ask (view s) q ≡ b) → front-image (B.front-if s q qs b o) ≡ A.front-if (view s) q qs b o
        by true  o = refl
        by false o = trans (dropped (B.front s qs)) (cong A.one-dropped (front-same s qs))

      -- The first machine, with the ledger beside the client
      drawing-with : (a : Nat) (c : A.Client) (ps : List Q) (d w l : Nat) {t : L} → A.ledger-of c ≡ t → A.Front t → A.State
      drawing-with a c ps d w l e f = A.drawing a c ps d w l (subst A.Front (sym e) f)

    mutual

      draw-same : (a : Nat) (s : B.State) → image (B.draw a s) ≡ A.draw a (image s)
      draw-same zero    s                       = refl
      draw-same (suc a) (B.state c qs ps d w l) = trans (draw-if-same a c qs ps d w l (meets (B.best c))) (cong (λ k → A.draw-if a (A.state (client-image c) qs ps d w l) (meets k)) (sym (best-image c)))

      draw-if-same : (a : Nat) (c : B.Client) (qs ps : List Q) (d w l : Nat) (b : Bool) → image (B.draw-if a (B.state c qs ps d w l) b) ≡ A.draw-if a (image (B.state c qs ps d w l)) b
      draw-if-same a c qs ps d w l true  = refl
      draw-if-same a c@(B.done s k)                   qs ps d w l false = trans (drawing-same a c ps d w l refl (B.front s qs)) (cong (A.drawing a (client-image c) ps d w l) (front-same s qs))
      draw-if-same a c@(B.waiting s k _ _ _ _ _ _) qs ps d w l false = trans (drawing-same a c ps d w l refl (B.front s qs)) (cong (A.drawing a (client-image c) ps d w l) (front-same s qs))

      drawing-same : (a : Nat) (c : B.Client) (ps : List Q) (d w l : Nat) (e : A.ledger-of (client-image c) ≡ view (B.ledger-of c)) (f : B.Front (B.ledger-of c)) →
                     image (B.drawing a c ps d w l f) ≡ drawing-with a (client-image c) ps d w l e (front-image f)
      drawing-same a c ps d w l e (B.none-left k)       = nothing-left e
        where
        nothing-left : {t : L} (e : A.ledger-of (client-image c) ≡ t) → A.state (client-image c) [] ps d (w + k) (l + suc a) ≡ drawing-with a (client-image c) ps d w l e (A.none-left k)
        nothing-left refl = refl
      drawing-same a c ps d w l e (B.then-pay k q qs o) =
        trans (draw-same a (B.state (B.with-ledger (payᵏ (B.ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l))
              (trans (cong (λ c → A.draw a (A.state c qs (ps ++ (q ∷ [])) (suc d) (w + k) l)) (trans (with-ledger-same (payᵏ (B.ledger-of c) q) c) (cong (λ t → A.with-ledger t (client-image c)) (paid-for (B.ledger-of c) q))))
                     (then-paid e o))
        where
        then-paid : {t : L} (e : A.ledger-of (client-image c) ≡ t) (o : ask t q ≡ true) →
                    A.draw a (A.state (A.with-ledger (pay t q) (client-image c)) qs (ps ++ (q ∷ [])) (suc d) (w + k) l) ≡ drawing-with a (client-image c) ps d w l e (A.then-pay k q qs o)
        then-paid refl o = refl

    turn-same : (w : B.Turn) (s : B.State) → image (B.turn w s) ≡ A.turn (turn-image w) (image s)
    turn-same (B.first a)  (B.state c qs ps d w l) = both (B.resume a c) (resume-same a c) (bill-same a c)
      where
      both : (x : B.Client × Nat) → account-image x ≡ A.resume a (client-image c) → billᴮ a c ≡ billᴬ a (client-image c) →
             A.state (client-image (fst x)) qs (ps ++ billᴮ a c) d w (l + snd x) ≡ A.solo a (A.state (client-image c) qs ps d w l)
      both x e f = trans (cong (λ (c , a) → A.state c qs (ps ++ billᴮ _ _) d w (l + a)) e) (cong (λ b → A.state (fst (A.resume a (client-image c))) qs (ps ++ b) d w (l + snd (A.resume a (client-image c)))) f)
    turn-same (B.second a) s                       = draw-same a s
    turn-same (B.offer rs) (B.state c qs ps d w l) = refl

    -- All turns
    run-same : (ws : List B.Turn) (s : B.State) → image (B.run ws s) ≡ A.run (turns-image ws) (image s)
    run-same []       s = refl
    run-same (w ∷ ws) s = trans (run-same ws (B.turn w s)) (cong (A.run (turns-image ws)) (turn-same w s))
