{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36K, the theorems for any client of CA31R, any queue and any moves.
--
-- * Nothing is paid twice, also not in a batch, although nobody reads the limits there (1).
-- * Each solve is paid or returned (2).
-- * What a look and an answer keep, all moves keep (3). So the best limits only get narrower.
-- * If a client is done, its best limits are inside those of its last ledger (4).

module CA36K.Paid where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (≤-refl)
open import CA13D.Arithmetic using (+-assoc ; +-zero ; smaller ; smaller-fits)
open import CA15C.Finite using (size)
open import CA30R.Ledger using (Limits ; from-to)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_ ; ⊒-refl ; ⊒-trans)
open import CA31R.Client
open import CA31R.Splits
open import CA34K.Once hiding (paid)
open import CA35K.Beside
import CA35K.Paid as Both
open import CA36K.Batches
open import CA36K.Inside using (larger-both)

-- What is read last is part of what is known.
second-is : (k k′ : Limits) → k′ ⊒ narrower k k′
second-is (from-to l h) (from-to l′ h′) = snd (larger-both l l′) , snd (smaller-fits h h′ (smaller h h′) (≤-refl (smaller h h′)))

private
  differ : {A : Set} → true ≡ false → A
  differ ()

module _ {L Q R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat) (solve pay : L → Q → L) where
  open Batched ask bounds questions last period solve pay

  ----------------------------------------------------------------------
  -- 1. Nothing is paid twice.

  module _ {Same : Q → Q → Set} (law : Law ask solve Same) (leaves : (t : L) (q : Q) → Law.Settled law (pay t q) q)
           (keeps : (t : L) (q p : Q) → Law.Settled law t p → Law.Settled law (pay t q) p) where
    open Law law

    private
      ledger-given = Both.ledger-given ask bounds questions last period solve pay
      Good = Both.Good ask bounds questions last period solve pay law leaves keeps

      -- For a batch that begins with this ledger, and with these questions paid
      Fine : List Q → Gathered → Set
      Fine ps g = Different Same (ps ++ new g) × Each (Settled (reached g)) (ps ++ new g)

      moved : (ps : List Q) (q : Q) (ns : List Q) → (ps ++ (q ∷ [])) ++ ns ≡ ps ++ (q ∷ ns)
      moved []       q ns = refl
      moved (p ∷ ps) q ns = cong (p ∷_) (moved ps q ns)

      none-added : (ps : List Q) → ps ++ [] ≡ ps
      none-added []       = refl
      none-added (p ∷ ps) = cong (p ∷_) (none-added ps)

      unmoved : (t : L) (ps : List Q) → Different Same ps → Each (Settled t) ps → Different Same (ps ++ []) × Each (Settled t) (ps ++ [])
      unmoved t ps e h = subst (λ ps → Different Same ps × Each (Settled t) ps) (sym (none-added ps)) (e , h)

      mutual

        gather-fine : (a : Nat) (t : L) (qs ps : List Q) → Different Same ps → Each (Settled t) ps → Fine ps (gather a t qs)
        gather-fine zero    t qs ps e h = unmoved t ps e h
        gather-fine (suc a) t qs ps e h = from-fine a t (front t qs) ps e h

        from-fine : (a : Nat) (t : L) (f : Front t) (ps : List Q) → Different Same ps → Each (Settled t) ps → Fine ps (gather-from a t f)
        from-fine a t (none-left k)       ps e h = unmoved t ps e h
        from-fine a t (then-pay k q qs o) ps e h =
          subst (λ ps → Different Same ps × Each (Settled (reached g)) ps) (moved ps q (new g))
            (gather-fine a (pay t q) qs (ps ++ (q ∷ []))
              (Both.different-++ ps (q ∷ []) e (tt , tt) (each-map (λ p s → (λ x → differ (trans (sym o) (closed t q p s x))) , tt) ps h))
              (Both.each-++ ps (q ∷ []) (each-map (λ p → keeps t q p) ps h) (leaves t q , tt)))
          where
          g = gather a (pay t q) qs

      -- A batch without a payment leaves the ledger as it was.
      mutual

        idle : (a : Nat) (t : L) (qs : List Q) → new (gather a t qs) ≡ [] → reached (gather a t qs) ≡ t
        idle zero    t qs _ = refl
        idle (suc a) t qs e = idle-from a t (front t qs) e

        idle-from : (a : Nat) (t : L) (f : Front t) → new (gather-from a t f) ≡ [] → reached (gather-from a t f) ≡ t
        idle-from a t (none-left k)       _ = refl
        idle-from a t (then-pay k q qs _) ()

      joined-good : (s : State) (g : Gathered) → (new g ≡ [] → reached g ≡ ledger-of (client s)) → Fine (paid s) g → Good (joined s g)
      joined-good (state c _ ps d w l) (gathered t qs []       m u) i (e , h) = Both.good e (subst (λ t → Each (Settled t) (ps ++ [])) (i refl) h)
      joined-good (state c _ ps d w l) (gathered t qs (n ∷ ns) m u) i (e , h) = Both.good e (subst (λ t → Each (Settled t) (ps ++ (n ∷ ns))) (sym (ledger-given t c)) h)

      batch-good : (a : Nat) (s : State) → Good s → Good (batch a s)
      batch-good a s@(state c qs ps d w l) (Both.good e h) with meets (best c)
      ... | true  = Both.good e h
      ... | false = joined-good s (gather a (ledger-of c) qs) (idle a (ledger-of c) qs) (gather-fine a (ledger-of c) qs ps e h)

      moves-good : (ws : List Move) (s : State) → Good s → Good (moves ws s)
      moves-good []             s g = g
      moves-good (turns w ∷ ws) s g = moves-good ws (turn w s) (Both.turn-good ask bounds questions last period solve pay law leaves keeps w s g)
      moves-good (group a ∷ ws) s g = moves-good ws (batch a s) (batch-good a s g)

    -- However the payments are grouped, no two of them are alike.
    PAID-ONCE : (ws : List Move) (c : Client) → Different Same (paid (moves ws (alone c)))
    PAID-ONCE ws c = Both.no-two (moves-good ws (alone c) (Both.good tt tt))

  ----------------------------------------------------------------------
  -- 2. The account

  private
    spent = Both.spent ask bounds questions last period solve pay

    suc-out : (a b : Nat) → a + suc b ≡ suc (a + b)
    suc-out zero    b = refl
    suc-out (suc a) b = cong suc (suc-out a b)

    size-++ : (xs ys : List Q) → size (xs ++ ys) ≡ size xs + size ys
    size-++ []       ys = refl
    size-++ (x ∷ xs) ys = cong suc (size-++ xs ys)

    mutual

      gather-counts : (a : Nat) (t : L) (qs : List Q) → size (new (gather a t qs)) + unused (gather a t qs) ≡ a
      gather-counts zero    t qs = refl
      gather-counts (suc a) t qs = from-counts a t (front t qs)

      from-counts : (a : Nat) (t : L) (f : Front t) → size (new (gather-from a t f)) + unused (gather-from a t f) ≡ suc a
      from-counts a t (none-left k)       = refl
      from-counts a t (then-pay k q qs _) = cong suc (gather-counts a (pay t q) qs)

    across : (p n l u : Nat) → (p + n) + (l + u) ≡ (p + l) + (n + u)
    across p n zero    u = trans (+-assoc p n u) (cong (_+ (n + u)) (sym (+-zero p)))
    across p n (suc l) u = trans (suc-out (p + n) (l + u)) (trans (cong suc (across p n l u)) (cong (_+ (n + u)) (sym (suc-out p l))))

    batch-spent : (a : Nat) (s : State) → spent (batch a s) ≡ spent s + a
    batch-spent a s@(state c qs ps d w l) with meets (best c)
    ... | true  = sym (+-assoc (size ps) l a)
    ... | false = trans (cong (_+ (l + unused g)) (size-++ ps (new g))) (trans (across (size ps) (size (new g)) l (unused g)) (cong ((size ps + l) +_) (gather-counts a (ledger-of c) qs)))
      where
      g = gather a (ledger-of c) qs

  given-in : List Move → Nat
  given-in []                      = 0
  given-in (turns (first a) ∷ ws)  = a + given-in ws
  given-in (turns (second a) ∷ ws) = a + given-in ws
  given-in (turns (offer _) ∷ ws)  = given-in ws
  given-in (group a ∷ ws)          = a + given-in ws

  -- Each solve is paid or returned.
  SPENT : (ws : List Move) (s : State) → size (paid (moves ws s)) + returned (moves ws s) ≡ (size (paid s) + returned s) + given-in ws
  SPENT []             s = sym (+-zero (spent s))
  SPENT (group a ∷ ws) s = trans (SPENT ws (batch a s)) (trans (cong (_+ given-in ws) (batch-spent a s)) (+-assoc (spent s) a (given-in ws)))
  SPENT (turns w ∷ ws) s = by w
    where
    one : (w : Turn) → spent (turn w s) ≡ spent s + Both.given ask bounds questions last period solve pay (w ∷ [])
    one w = Both.all-spent ask bounds questions last period solve pay (w ∷ []) s
    by : (w : Turn) → spent (moves ws (turn w s)) ≡ spent s + given-in (turns w ∷ ws)
    by (first a)  = trans (SPENT ws (turn (first a) s)) (trans (cong (_+ given-in ws) (one (first a))) (trans (+-assoc (spent s) (a + 0) (given-in ws)) (cong (λ b → spent s + (b + given-in ws)) (+-zero a))))
    by (second a) = trans (SPENT ws (turn (second a) s)) (trans (cong (_+ given-in ws) (one (second a))) (trans (+-assoc (spent s) (a + 0) (given-in ws)) (cong (λ b → spent s + (b + given-in ws)) (+-zero a))))
    by (offer rs) = trans (SPENT ws (turn (offer rs) s)) (cong (_+ given-in ws) (trans (one (offer rs)) (+-zero (spent s))))

  ----------------------------------------------------------------------
  -- 3. What a look and an answer keep, all moves keep.

  module _ (P : L → Limits → Set) (checked : (t : L) (k : Limits) → P t k → P t (narrower k (bounds t)))
           (answered : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → P t k → P (solve t q) k)
           (paid-for : (t : L) (k : Limits) (q : Q) → ask t q ≡ true → P t k → P (pay t q) k) where
    open Keeps ask bounds questions last period P checked

    private
      given-keeps : (t : L) (c : Client) → P t (best c) → Holds (with-ledger t c)
      given-keeps t (done _ k)                  p = next-keeps [] t (narrower k (bounds t)) (checked t k p)
      given-keeps t (waiting _ k _ q qs rs _ _) p = check-keeps rs (q ∷ qs) t (narrower k (bounds t)) _ refl (checked t k p)

      mutual

        gather-keeps : (k : Limits) (a : Nat) (t : L) (qs : List Q) → P t k → P (reached (gather a t qs)) k
        gather-keeps k zero    t qs p = p
        gather-keeps k (suc a) t qs p = from-keeps k a t (front t qs) p

        from-keeps : (k : Limits) (a : Nat) (t : L) (f : Front t) → P t k → P (reached (gather-from a t f)) k
        from-keeps k a t (none-left _)       p = p
        from-keeps k a t (then-pay _ q qs o) p = gather-keeps k a (pay t q) qs (paid-for t k q o p)

      joined-keeps : (s : State) (g : Gathered) → Holds (client s) → P (reached g) (best (client s)) → Holds (client (joined s g))
      joined-keeps s (gathered t qs []       m u) h p = h
      joined-keeps s (gathered t qs (_ ∷ _) m u) h p = given-keeps t (client s) p

    batch-keeps : (a : Nat) (s : State) → Holds (client s) → Holds (client (batch a s))
    batch-keeps a s h with meets (best (client s))
    ... | true  = h
    ... | false = joined-keeps s g h (gather-keeps (best (client s)) a (ledger-of (client s)) (queue s) h)
      where
      g = gather a (ledger-of (client s)) (queue s)

    moves-keep : (ws : List Move) (s : State) → Holds (client s) → Holds (client (moves ws s))
    moves-keep []             s h = h
    moves-keep (turns w ∷ ws) s h = moves-keep ws (turn w s) (Both.run-keeps ask bounds questions last period solve pay P checked answered paid-for (w ∷ []) s h)
    moves-keep (group a ∷ ws) s h = moves-keep ws (batch a s) (batch-keeps a s h)

  NARROWER : (ws : List Move) (s : State) → best (client s) ⊒ best (client (moves ws s))
  NARROWER ws s = moves-keep (λ _ k → best (client s) ⊒ k) (λ t k p → ⊒-trans (best (client s)) k (narrower k (bounds t)) p (narrower-is k (bounds t)))
    (λ _ _ _ _ p → p) (λ _ _ _ _ p → p) ws s (⊒-refl (best (client s)))

  ----------------------------------------------------------------------
  -- 4. A client that is done has read the limits of its last ledger.

  Looked : Client → Set
  Looked (done t k)                  = bounds t ⊒ k
  Looked (waiting _ _ _ _ _ _ _ _) = ⊤

  private
    mutual

      next-looked : (rs : List R) (t : L) (k : Limits) (b : Bool) (u : meets k ≡ b) → bounds t ⊒ k → Looked (next-if rs t k b u)
      next-looked rs       t k true  _ h = h
      next-looked []       t k false u h = finish-looked t k u (search t (last t)) h
      next-looked (r ∷ rs) t k false u h = go-looked rs t k period u (search t (questions r t))

      finish-looked : (t : L) (k : Limits) (u : meets k ≡ false) (s : Next t) → bounds t ⊒ k → Looked (finish t k u s)
      finish-looked t k u none          h = h
      finish-looked t k u (found _ _ _) h = tt

      go-looked : (rs : List R) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) (s : Next t) → Looked (go rs t k d u s)
      go-looked rs t k d u none          = next-looked rs t (narrower k (bounds t)) _ refl (second-is k (bounds t))
      go-looked rs t k d u (found _ _ _) = tt

    check-looked : (rs : List R) (qs : List Q) (t : L) (k : Limits) (b : Bool) (u : meets k ≡ b) → bounds t ⊒ k → Looked (check-if rs qs t k b u)
    check-looked rs qs t k true  _ h = h
    check-looked rs qs t k false u h = go-looked rs t k period u (search t qs)

    onward-looked : (rs : List R) (qs : List Q) (t : L) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) → Looked (onward rs qs t k d u)
    onward-looked rs qs t k nothing        u = go-looked rs t k nothing u (search t qs)
    onward-looked rs qs t k (just (suc d)) u = go-looked rs t k (just d) u (search t qs)
    onward-looked rs qs t k (just zero)    u = check-looked rs qs t (narrower k (bounds t)) _ refl (second-is k (bounds t))

    resume-looked : (a : Nat) (c : Client) → Looked c → Looked (fst (resume a c))
    resume-looked a       (done _ _)                   h = h
    resume-looked zero    (waiting _ _ _ _ _ _ _ _)   h = h
    resume-looked (suc a) (waiting t k d q qs rs u _) h = resume-looked a (onward rs qs (solve t q) k d u) (onward-looked rs qs (solve t q) k d u)

    given-looked : (t : L) (c : Client) → Looked (with-ledger t c)
    given-looked t (done _ k)                  = next-looked [] t (narrower k (bounds t)) _ refl (second-is k (bounds t))
    given-looked t (waiting _ k _ q qs rs _ _) = check-looked rs (q ∷ qs) t (narrower k (bounds t)) _ refl (second-is k (bounds t))

    mutual

      draw-looked : (a : Nat) (s : State) → Looked (client s) → Looked (client (draw a s))
      draw-looked zero    s h = h
      draw-looked (suc a) s h = draw-if-looked a s (meets (best (client s))) h

      draw-if-looked : (a : Nat) (s : State) (b : Bool) → Looked (client s) → Looked (client (draw-if a s b))
      draw-if-looked a (state c qs ps d w l) true  h = h
      draw-if-looked a (state c qs ps d w l) false h = drawing-looked a c ps d w l (front (ledger-of c) qs) h

      drawing-looked : (a : Nat) (c : Client) (ps : List Q) (d w l : Nat) (f : Front (ledger-of c)) → Looked c → Looked (client (drawing a c ps d w l f))
      drawing-looked a c ps d w l (none-left k)       h = h
      drawing-looked a c ps d w l (then-pay k q qs _) h = draw-looked a (state (with-ledger (pay (ledger-of c) q) c) qs (ps ++ (q ∷ [])) (suc d) (w + k) l) (given-looked (pay (ledger-of c) q) c)

    batch-looked : (a : Nat) (s : State) → Looked (client s) → Looked (client (batch a s))
    batch-looked a s h with meets (best (client s))
    ... | true  = h
    ... | false = by (gather a (ledger-of (client s)) (queue s))
      where
      by : (g : Gathered) → Looked (client (joined s g))
      by (gathered t qs []      m u) = h
      by (gathered t qs (_ ∷ _) m u) = given-looked t (client s)

  opened-looked : (rs : List R) (t : L) → Looked (opened rs t)
  opened-looked rs t = next-looked rs t (bounds t) _ refl (⊒-refl (bounds t))

  LOOKED : (ws : List Move) (s : State) → Looked (client s) → Looked (client (moves ws s))
  LOOKED []                       s h = h
  LOOKED (turns (first a) ∷ ws)  s h = LOOKED ws (turn (first a) s) (resume-looked a (client s) h)
  LOOKED (turns (second a) ∷ ws) s h = LOOKED ws (draw a s) (draw-looked a s h)
  LOOKED (turns (offer rs) ∷ ws) s h = LOOKED ws (turn (offer rs) s) h
  LOOKED (group a ∷ ws)          s h = LOOKED ws (batch a s) (batch-looked a s h)
