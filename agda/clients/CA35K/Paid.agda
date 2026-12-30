{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35K, the theorems for every client and every queue.
--
-- * With CA34K's law nothing is paid twice, for all turns and whatever is offered in between.
-- * Two turns of the same source in a row are one turn with both numbers of solves.
-- * Each solve is paid or returned, and each question that is offered is paid, dropped or still in the queue.

module CA35K.Paid where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import CA13D.Arithmetic using (+-assoc ; +-zero ; +-comm)
open import CA15C.Finite using (size)
open import CA30R.Ledger using (Limits)
open import CA31E.Resume using (meets)
open import CA31R.Client
open import CA31R.Splits
open import CA34K.Once hiding (paid)
open import CA35K.Beside

private variable
  A : Set

private
  differ : {A : Set} → true ≡ false → A
  differ ()

  plus : {a b c e : Nat} → a ≡ b → c ≡ e → a + c ≡ b + e
  plus refl refl = refl

  ++-assoc : (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
  ++-assoc []       ys zs = refl
  ++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

  ++-nothing : (xs : List A) → xs ++ [] ≡ xs
  ++-nothing []       = refl
  ++-nothing (x ∷ xs) = cong (x ∷_) (++-nothing xs)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

  suc-out : (a b : Nat) → a + suc b ≡ suc (a + b)
  suc-out zero    b = refl
  suc-out (suc a) b = cong suc (suc-out a b)

each-++ : {P : A → Set} (xs ys : List A) → Each P xs → Each P ys → Each P (xs ++ ys)
each-++ []       ys _        q = q
each-++ (x ∷ xs) ys (p , ps) q = p , each-++ xs ys ps q

different-++ : {Same : A → A → Set} (xs ys : List A) → Different Same xs → Different Same ys → Each (λ x → Each (λ y → Same y x → ⊥) ys) xs → Different Same (xs ++ ys)
different-++ []       ys _        e _        = e
different-++ (x ∷ xs) ys (d , ds) e (h , hs) = each-++ xs ys d h , different-++ xs ys ds e hs

module _ {L Q R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L) where
  open Two ask bounds questions last period solve pay
  private
    pays = bill ask bounds questions last period solve

  -- The client has the ledger that it is given.
  ledger-given : (t : L) (c : Client) → ledger-of (with-ledger t c) ≡ t
  ledger-given t (done _ k)                  = Keeps.next-keeps ask bounds questions last period (λ t′ _ → t′ ≡ t) (λ _ _ p → p) [] t (narrower k (bounds t)) refl
  ledger-given t (waiting _ k _ q qs rs _ _) = Keeps.check-keeps ask bounds questions last period (λ t′ _ → t′ ≡ t) (λ _ _ p → p) rs (q ∷ qs) t (narrower k (bounds t)) _ refl refl

  ----------------------------------------------------------------------
  -- 1. Nothing is paid twice.

  -- An answer that comes from the queue must leave the same sign, and keep the earlier ones.
  module _ {Same : Q → Q → Set} (law : Law ask solve Same) (leaves : (t : L) (q : Q) → Law.Settled law (pay t q) q)
           (keeps : (t : L) (q p : Q) → Law.Settled law t p → Law.Settled law (pay t q) p) where
    open Law law
    open WithLaw ask bounds questions last period solve law using (settled-still ; never-paid ; paid-once ; all-settled)

    -- No two that were paid are alike, and all of them are settled in the ledger.
    record Good (s : State) : Set where
      constructor good
      field
        no-two  : Different Same (paid s)
        settled : Each (Settled (ledger-of (client s))) (paid s)
    open Good public

    private
      mutual

        draw-good : (a : Nat) (s : State) → Good s → Good (draw a s)
        draw-good zero    s                       g = g
        draw-good (suc a) s@(state c qs ps d w l) g = draw-if-good a c qs ps d w l (meets (best c)) g

        draw-if-good : (a : Nat) (c : Client) (qs ps : List Q) (d w l : Nat) (b : Bool) → Good (state c qs ps d w l) → Good (draw-if a (state c qs ps d w l) b)
        draw-if-good a c qs ps d w l true  (good e h) = good e h
        draw-if-good a c qs ps d w l false (good e h) = drawing-good a c ps d w l (front (ledger-of c) qs) e h

        drawing-good : (a : Nat) (c : Client) (ps : List Q) (d w l : Nat) (f : Front (ledger-of c)) → Different Same ps → Each (Settled (ledger-of c)) ps → Good (drawing a c ps d w l f)
        drawing-good a c ps d w l (none-left k)       e h = good e h
        drawing-good a c ps d w l (then-pay k q qs o) e h = draw-good a _ (good
          (different-++ ps (q ∷ []) e (tt , tt) (each-map (λ p g → (λ s → differ (trans (sym o) (closed (ledger-of c) q p g s))) , tt) ps h))
          (subst (λ t → Each (Settled t) (ps ++ (q ∷ []))) (sym (ledger-given (pay (ledger-of c) q) c))
            (each-++ ps (q ∷ []) (each-map (λ p → keeps (ledger-of c) q p) ps h) (leaves (ledger-of c) q , tt))))

      solo-good : (a : Nat) (s : State) → Good s → Good (solo a s)
      solo-good a (state c qs ps d w l) (good e h) = good
        (different-++ ps (pays a c) e (paid-once a c) (each-map (λ p → never-paid a c p) ps h))
        (each-++ ps (pays a c) (each-map (λ p → settled-still a c p) ps h) (all-settled a c))

    turn-good : (w : Turn) (s : State) → Good s → Good (turn w s)
    turn-good (first a)  s g          = solo-good a s g
    turn-good (second a) s g          = draw-good a s g
    turn-good (offer rs) s (good e h) = good e h

    run-good : (ws : List Turn) (s : State) → Good s → Good (run ws s)
    run-good []       s g = g
    run-good (w ∷ ws) s g = run-good ws (turn w s) (turn-good w s g)

    -- Whose turn it is and what is offered doesn't matter: a question is paid once, by the client or from the queue.
    paid-once-by-both : (ws : List Turn) (c : Client) → Different Same (paid (run ws (alone c)))
    paid-once-by-both ws c = no-two (run-good ws (alone c) (good tt tt))

    -- What was settled at the start isn't paid at all.
    known-not-paid : (ws : List Turn) (c : Client) (p : Q) → Settled (ledger-of c) p → Each (λ q → Same q p → ⊥) (paid (run ws (alone c)))
    known-not-paid ws c p h = without-first (paid-from ws (alone c) (p ∷ [])) (no-two (run-good ws (state c [] (p ∷ []) 0 0 0) (good (tt , tt) (h , tt))))
      where
      without-first : {ps : List Q} → paid (run ws (state c [] (p ∷ []) 0 0 0)) ≡ p ∷ ps → Different Same (paid (run ws (state c [] (p ∷ []) 0 0 0))) → Each (λ q → Same q p → ⊥) ps
      without-first e g = fst (subst (Different Same) e g)

      -- What was paid before is only copied.
      before : List Q → State → State
      before es (state c qs ps d w l) = state c qs (es ++ ps) d w l

      paid-from : (ws : List Turn) (s : State) (es : List Q) → paid (run ws (before es s)) ≡ es ++ paid (run ws s)
      paid-from ws s es = trans (cong paid (run-before ws s)) refl
        where
        mutual

          draw-before : (a : Nat) (s : State) → draw a (before es s) ≡ before es (draw a s)
          draw-before zero    s                     = refl
          draw-before (suc a) (state c qs ps d w l) = draw-if-before a c qs ps d w l (meets (best c))

          draw-if-before : (a : Nat) (c : Client) (qs ps : List Q) (d w l : Nat) (b : Bool) → draw-if a (state c qs (es ++ ps) d w l) b ≡ before es (draw-if a (state c qs ps d w l) b)
          draw-if-before a c qs ps d w l true  = refl
          draw-if-before a c qs ps d w l false = drawing-before a c ps d w l (front (ledger-of c) qs)

          drawing-before : (a : Nat) (c : Client) (ps : List Q) (d w l : Nat) (f : Front (ledger-of c)) → drawing a c (es ++ ps) d w l f ≡ before es (drawing a c ps d w l f)
          drawing-before a c ps d w l (none-left k)       = refl
          drawing-before a c ps d w l (then-pay k q qs _) = trans (cong (λ ps → draw a (state (with-ledger (pay (ledger-of c) q) c) qs ps (suc d) (w + k) l)) (++-assoc es ps (q ∷ [])))
            (draw-before a (state (with-ledger (pay (ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l))

        turn-before : (w : Turn) (s : State) → turn w (before es s) ≡ before es (turn w s)
        turn-before (first a)  (state c qs ps d w l) = cong (λ ps → state (fst (resume a c)) qs ps d w (l + snd (resume a c))) (++-assoc es ps (pays a c))
        turn-before (second a) s                     = draw-before a s
        turn-before (offer rs) (state c qs ps d w l) = refl

        run-before : (ws : List Turn) (s : State) → run ws (before es s) ≡ before es (run ws s)
        run-before []       s = refl
        run-before (w ∷ ws) s = trans (cong (run ws) (turn-before w s)) (run-before ws (turn w s))

  ----------------------------------------------------------------------
  -- 2. Turns of one source in a row

  private
    over : (l a b : Nat) → (l + suc a) + suc b ≡ l + suc (a + suc b)
    over l a b = +-assoc l (suc a) (suc b)

    stopped : (b : Nat) (c : Client) (qs ps : List Q) (d w l : Nat) → meets (best c) ≡ true → draw b (state c qs ps d w l) ≡ state c qs ps d w (l + b)
    stopped zero    c qs ps d w l m = cong (state c qs ps d w) (sym (+-zero l))
    stopped (suc b) c qs ps d w l m = cong (draw-if b (state c qs ps d w l)) m

    exhausted : (b : Nat) (c : Client) (ps : List Q) (d w l : Nat) → meets (best c) ≡ false → draw b (state c [] ps d w l) ≡ state c [] ps d w (l + b)
    exhausted zero    c ps d w l m = cong (state c [] ps d w) (sym (+-zero l))
    exhausted (suc b) c ps d w l m = trans (cong (draw-if b (state c [] ps d w l)) m) (cong (λ w → state c [] ps d w (l + suc b)) (+-zero w))

    mutual

      draw-twice : (a b : Nat) (s : State) → draw b (draw a s) ≡ draw (a + b) s
      draw-twice zero    b s                     = refl
      draw-twice (suc a) b (state c qs ps d w l) = draw-if-twice a b c qs ps d w l (meets (best c)) refl

      draw-if-twice : (a b : Nat) (c : Client) (qs ps : List Q) (d w l : Nat) (m : Bool) → meets (best c) ≡ m →
                      draw b (draw-if a (state c qs ps d w l) m) ≡ draw-if (a + b) (state c qs ps d w l) m
      draw-if-twice a b c qs ps d w l true  m = trans (stopped b c qs ps d w (l + suc a) m) (cong (state c qs ps d w) (+-assoc l (suc a) b))
      draw-if-twice a b c qs ps d w l false m = drawing-twice a b c ps d w l m (front (ledger-of c) qs)

      drawing-twice : (a b : Nat) (c : Client) (ps : List Q) (d w l : Nat) → meets (best c) ≡ false → (f : Front (ledger-of c)) → draw b (drawing a c ps d w l f) ≡ drawing (a + b) c ps d w l f
      drawing-twice a b c ps d w l m (none-left k)       = trans (exhausted b c ps d (w + k) (l + suc a) m) (cong (state c [] ps d (w + k)) (+-assoc l (suc a) b))
      drawing-twice a b c ps d w l m (then-pay k q qs _) = draw-twice a b (state (with-ledger (pay (ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l)

    -- The client, what is left and what is paid, for two parts in which the second one doesn't get what the first one left
    parts-left : (a b : Nat) (c : Client) → let c′ = fst (resume a c) in
                 (fst (resume b c′) ≡ fst (resume (a + b) c)) × ((snd (resume a c) + snd (resume b c′) ≡ snd (resume (a + b) c)) × (pays a c ++ pays b c′ ≡ pays (a + b) c))
    parts-left a       b (done _ _)                    = refl , refl , refl
    parts-left zero    b (waiting _ _ _ _ _ _ _ _)     = refl , refl , refl
    parts-left (suc a) b (waiting t k d q qs rs u _) = let e , f , g = parts-left a b (onward rs qs (solve t q) k d u) in e , f , cong (q ∷_) g

  second-parts : (a b : Nat) (ws : List Turn) (s : State) → run (second a ∷ second b ∷ ws) s ≡ run (second (a + b) ∷ ws) s
  second-parts a b ws s = cong (run ws) (draw-twice a b s)

  first-parts : (a b : Nat) (ws : List Turn) (s : State) → run (first a ∷ first b ∷ ws) s ≡ run (first (a + b) ∷ ws) s
  first-parts a b ws (state c qs ps d w l) = cong (run ws) (same (parts-left a b c))
    where
    same : _ → solo b (solo a (state c qs ps d w l)) ≡ solo (a + b) (state c qs ps d w l)
    same (e , f , g) = trans (cong (λ c″ → state c″ qs ((ps ++ pays a c) ++ pays b (fst (resume a c))) d w ((l + snd (resume a c)) + snd (resume b (fst (resume a c))))) e)
      (trans (cong (λ ps → state (fst (resume (a + b) c)) qs ps d w _) (trans (++-assoc ps (pays a c) _) (cong (ps ++_) g)))
        (cong (state (fst (resume (a + b) c)) qs (ps ++ pays (a + b) c) d w) (trans (+-assoc l (snd (resume a c)) _) (cong (l +_) f))))

  nothing-first : (ws : List Turn) (c : Client) → run (first 0 ∷ ws) (alone c) ≡ run ws (alone c)
  nothing-first ws (done _ _)                  = refl
  nothing-first ws (waiting _ _ _ _ _ _ _ _) = refl

  ----------------------------------------------------------------------
  -- 3. The accounts

  given : List Turn → Nat
  given []              = 0
  given (first a ∷ ws)  = a + given ws
  given (second a ∷ ws) = a + given ws
  given (offer _ ∷ ws)  = given ws

  offered : List Turn → List Q
  offered []              = []
  offered (first _ ∷ ws)  = offered ws
  offered (second _ ∷ ws) = offered ws
  offered (offer rs ∷ ws) = rs ++ offered ws

  spent handled : State → Nat
  spent   s = size (paid s) + returned s
  handled s = (drawn s + wasted s) + size (queue s)

  private
    -- (d + (w + k)) + 0 and the like
    Counted : {t : L} → Front t → Nat → Set
    Counted (none-left k)       n = k ≡ n
    Counted (then-pay k q qs _) n = k + suc (size qs) ≡ n

    front-counts : (t : L) (qs : List Q) → Counted (front t qs) (size qs)
    front-counts t []       = refl
    front-counts t (q ∷ qs) = by (ask t q) refl
      where
      later : (f : Front t) → Counted f (size qs) → Counted (one-dropped f) (suc (size qs))
      later (none-left k)       e = cong suc e
      later (then-pay k _ _ _) e = cong suc e
      by : (b : Bool) (o : ask t q ≡ b) → Counted (front-if t q qs b o) (suc (size qs))
      by true  o = refl
      by false o = later (front t qs) (front-counts t qs)

    one-more : (ps : List Q) (q : Q) (l a : Nat) → (size (ps ++ (q ∷ [])) + l) + a ≡ (size ps + l) + suc a
    one-more ps q l a = trans (cong (λ s → (s + l) + a) (trans (size-++ ps (q ∷ [])) (+-comm (size ps) 1))) (sym (suc-out (size ps + l) a))

    dropped-all : (d w k n : Nat) → k ≡ n → (d + (w + k)) + 0 ≡ (d + w) + n
    dropped-all d w k n e = trans (+-zero _) (trans (sym (+-assoc d w k)) (cong ((d + w) +_) e))

    dropped-some : (d w k r n : Nat) → k + suc r ≡ n → (suc d + (w + k)) + r ≡ (d + w) + n
    dropped-some d w k r n e = trans (cong (λ z → suc (z + r)) (sym (+-assoc d w k))) (trans (sym (suc-out ((d + w) + k) r)) (trans (+-assoc (d + w) k (suc r)) (cong ((d + w) +_) e)))

    mutual

      draw-counts : (a : Nat) (s : State) → (spent (draw a s) ≡ spent s + a) × (handled (draw a s) ≡ handled s)
      draw-counts zero    s                     = sym (+-zero (spent s)) , refl
      draw-counts (suc a) (state c qs ps d w l) = draw-if-counts a c qs ps d w l (meets (best c))

      draw-if-counts : (a : Nat) (c : Client) (qs ps : List Q) (d w l : Nat) (b : Bool) →
                       (spent (draw-if a (state c qs ps d w l) b) ≡ (size ps + l) + suc a) × (handled (draw-if a (state c qs ps d w l) b) ≡ (d + w) + size qs)
      draw-if-counts a c qs ps d w l true  = sym (+-assoc (size ps) l (suc a)) , refl
      draw-if-counts a c qs ps d w l false = drawing-counts a c ps d w l (size qs) (front (ledger-of c) qs) (front-counts (ledger-of c) qs)

      drawing-counts : (a : Nat) (c : Client) (ps : List Q) (d w l n : Nat) (f : Front (ledger-of c)) → Counted f n →
                       (spent (drawing a c ps d w l f) ≡ (size ps + l) + suc a) × (handled (drawing a c ps d w l f) ≡ (d + w) + n)
      drawing-counts a c ps d w l n (none-left k)       e = sym (+-assoc (size ps) l (suc a)) , dropped-all d w k n e
      drawing-counts a c ps d w l n (then-pay k q qs _) e =
        let p , r = draw-counts a (state (with-ledger (pay (ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l)
        in trans p (one-more ps q l a) , trans r (dropped-some d w k (size qs) n e)

    solo-spent : (a : Nat) (s : State) → spent (solo a s) ≡ spent s + a
    solo-spent a (state c qs ps d w l) = trans (cong (_+ (l + r)) (size-++ ps (pays a c))) (trans (across (size ps) (size (pays a c)) l r)
      (cong ((size ps + l) +_) (paid-and-left ask bounds questions last period solve a c)))
      where
      r = snd (resume a c)
      across : (p b l r : Nat) → (p + b) + (l + r) ≡ (p + l) + (b + r)
      across p b l r = trans (+-assoc p b (l + r)) (trans (cong (p +_) (trans (sym (+-assoc b l r)) (trans (cong (_+ r) (+-comm b l)) (+-assoc l b r)))) (sym (+-assoc p l (b + r))))

  -- Each solve is paid or returned.
  all-spent : (ws : List Turn) (s : State) → spent (run ws s) ≡ spent s + given ws
  all-spent []              s = sym (+-zero (spent s))
  all-spent (first a ∷ ws)  s = trans (all-spent ws (solo a s)) (trans (cong (_+ given ws) (solo-spent a s)) (+-assoc (spent s) a (given ws)))
  all-spent (second a ∷ ws) s = trans (all-spent ws (draw a s)) (trans (cong (_+ given ws) (fst (draw-counts a s))) (+-assoc (spent s) a (given ws)))
  all-spent (offer rs ∷ ws) s = all-spent ws (turn (offer rs) s)

  -- Each question of the queue is paid, dropped or still there.
  all-handled : (ws : List Turn) (s : State) → handled (run ws s) ≡ handled s + size (offered ws)
  all-handled []              s                        = sym (+-zero (handled s))
  all-handled (first a ∷ ws)  s                        = all-handled ws (solo a s)
  all-handled (second a ∷ ws) s                        = trans (all-handled ws (draw a s)) (cong (_+ size (offered ws)) (snd (draw-counts a s)))
  all-handled (offer rs ∷ ws) s@(state c qs ps d w l) = trans (all-handled ws (turn (offer rs) s)) (trans (cong (λ n → ((d + w) + n) + size (offered ws)) (size-++ qs rs))
    (trans (cong (_+ size (offered ws)) (sym (+-assoc (d + w) (size qs) (size rs)))) (trans (+-assoc ((d + w) + size qs) (size rs) _) (cong (((d + w) + size qs) +_) (sym (size-++ rs (offered ws)))))))

  ----------------------------------------------------------------------
  -- 4. What a checkpoint and a solve keep, both together keep.

  module _ (P : L → Limits → Set) (checked : (t : L) (k : Limits) → P t k → P t (narrower k (bounds t)))
           (answered : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → P t k → P (solve t q) k)
           (paid-for : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → P t k → P (pay t q) k) where
    open Keeps ask bounds questions last period P checked

    private
      given-keeps : (t : L) (c : Client) → P t (best c) → Holds (with-ledger t c)
      given-keeps t (done _ k)                  p = next-keeps [] t (narrower k (bounds t)) (checked t k p)
      given-keeps t (waiting _ k _ q qs rs _ _) p = check-keeps rs (q ∷ qs) t (narrower k (bounds t)) _ refl (checked t k p)

      mutual

        draw-keeps : (a : Nat) (s : State) → Holds (client s) → Holds (client (draw a s))
        draw-keeps zero    s                     p = p
        draw-keeps (suc a) (state c qs ps d w l) p = draw-if-keeps a c qs ps d w l (meets (best c)) p

        draw-if-keeps : (a : Nat) (c : Client) (qs ps : List Q) (d w l : Nat) (b : Bool) → Holds c → Holds (client (draw-if a (state c qs ps d w l) b))
        draw-if-keeps a c qs ps d w l true  p = p
        draw-if-keeps a c qs ps d w l false p = drawing-keeps a c ps d w l (front (ledger-of c) qs) p

        drawing-keeps : (a : Nat) (c : Client) (ps : List Q) (d w l : Nat) (f : Front (ledger-of c)) → Holds c → Holds (client (drawing a c ps d w l f))
        drawing-keeps a c ps d w l (none-left k)       p = p
        drawing-keeps a c ps d w l (then-pay k q qs o) p = draw-keeps a (state (with-ledger (pay (ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l)
          (given-keeps (pay (ledger-of c) q) c (paid-for (ledger-of c) (best c) q o p))

    run-keeps : (ws : List Turn) (s : State) → Holds (client s) → Holds (client (run ws s))
    run-keeps []              s p = p
    run-keeps (first a ∷ ws)  s p = run-keeps ws (solo a s) (resume-keeps solve answered a (client s) p)
    run-keeps (second a ∷ ws) s p = run-keeps ws (draw a s) (draw-keeps a s p)
    run-keeps (offer rs ∷ ws) s p = run-keeps ws (turn (offer rs) s) p
