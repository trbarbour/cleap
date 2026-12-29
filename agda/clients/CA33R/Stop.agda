{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33R, a client of CA31R with a certificate beside it, for any ledger, questions and limits, and
-- any certificate. The certificate is brought up to date after each answer. As soon as it has a number,
-- the client has no question any more and both limits are that number. When the client has no question
-- of its own left and the certificate has no number yet, the client asks for what the certificate lacks.
--
-- * After the solve that completes the certificate the client is done and knows the number.
-- * With the same solves it is never behind the client without the certificate.
-- * A client that is done knows the number, or its certificate has no question that is worth a solve.
--
-- That parts don't matter and that limits only narrow holds for every client of CA31R, so for this one.

module CA33R.Stop where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_ ; ≤-refl)
open import CA10E.Budgets using (≤-trans)
open import CA13D.Arithmetic using (_≤ᵇ_ ; Means ; tested ; choose ; smaller ; smaller-fits ; smaller-greatest)
open import CA30R.Ledger using (Limits ; from-to ; lowest ; highest ; larger)
open import CA31E.Resume using (meets)
open import CA31E.Splits using (_⊒_ ; ⊒-refl ; ⊒-trans)
open import CA31R.Client
open import CA31R.Splits
open import CA32P.Escape using (exactly)

private
  larger-least : (a b z : Nat) → a ≤ z → b ≤ z → larger a b ≤ z
  larger-least a b z p q = by (a ≤ᵇ b)
    where
    by : (d : Bool) → choose d b a ≤ z
    by true  = q
    by false = p

  larger-both : (a b : Nat) → (a ≤ larger a b) × (b ≤ larger a b)
  larger-both a b = by (a ≤ᵇ b) (tested a b)
    where
    weaker : (b a : Nat) → suc b ≤ a → b ≤ a
    weaker zero    a       _ = tt
    weaker (suc b) zero    ()
    weaker (suc b) (suc a) p = weaker b a p

    by : (d : Bool) → Means a b d → (a ≤ choose d b a) × (b ≤ choose d b a)
    by true  p = p , ≤-refl b
    by false p = ≤-refl a , weaker b a p

  narrower-both : (k k′ m m′ : Limits) → k ⊒ k′ → m ⊒ m′ → narrower k m ⊒ narrower k′ m′
  narrower-both (from-to l h) (from-to l′ h′) (from-to e g) (from-to e′ g′) (p , q) (r , s) =
      larger-least l e (larger l′ e′) (≤-trans l l′ (larger l′ e′) p (fst (larger-both l′ e′))) (≤-trans e e′ (larger l′ e′) r (snd (larger-both l′ e′)))
    , smaller-greatest h g w (≤-trans w h′ h (fst both) q) (≤-trans w g′ g (snd both) s)
    where
    w = smaller h′ g′
    both = smaller-fits h′ g′ w (≤-refl w)

  to-true : (a b : Nat) → a ≤ b → (a ≤ᵇ b) ≡ true
  to-true zero    b       p = refl
  to-true (suc a) zero    ()
  to-true (suc a) (suc b) p = to-true a b p

  if-true : (a b : Nat) → (a ≤ᵇ b) ≡ true → a ≤ b
  if-true zero    b       e = tt
  if-true (suc a) zero    ()
  if-true (suc a) (suc b) e = if-true a b e

  differ : {A : Set} → true ≡ false → A
  differ ()

  nothing-just : {A : Set} {u : Nat} → nothing ≡ just u → A
  nothing-just ()

  -- Limits that are narrowed to one number meet.
  one-number : (k : Limits) (u : Nat) → meets (narrower k (exactly u)) ≡ true
  one-number (from-to l h) u = to-true (smaller h u) (larger l u)
    (≤-trans (smaller h u) u (larger l u) (snd (smaller-fits h u (smaller h u) (≤-refl (smaller h u)))) (snd (larger-both l u)))

------------------------------------------------------------------------
-- 1. What computes

module Certified {L Q C R : Set} (ask : L → Q → Bool) (bounds : L → Limits) (questions : R → L → List Q) (last : L → List Q) (period : Maybe Nat)
                 (solve : L → Q → L) (advance : L → C → C) (number-of : C → Maybe Nat) (asks-for : C → List Q) where

  unless-known : Maybe Nat → Bool → Bool
  unless-known nothing  b = b
  unless-known (just _) _ = false

  limits-with : Maybe Nat → Limits → Limits
  limits-with nothing  k = k
  limits-with (just u) _ = exactly u

  -- The second list, if the first one has nothing that is worth a solve
  or-worth : L → List Q → List Q → List Q
  or-worth t []       rs = rs
  or-worth t (q ∷ qs) rs = choose (ask t q) (q ∷ qs) (or-worth t qs rs)

  ask-with : L × C → Q → Bool
  ask-with (t , c) q = unless-known (number-of c) (ask t q)

  bounds-with : L × C → Limits
  bounds-with (t , c) = limits-with (number-of c) (bounds t)

  questions-with : R → L × C → List Q
  questions-with r (t , _) = questions r t

  last-with : L × C → List Q
  last-with (t , c) = or-worth t (last t) (asks-for c)

  solve-with : L × C → Q → L × C
  solve-with (t , c) q = by (solve t q)
    where
    by : L → L × C
    by t = t , advance t c

  open Clients R ask-with public
  open Between bounds-with questions-with last-with period public
  open Given solve-with public

  private
    module B  = Clients R ask
    module Bᵇ = B.Between bounds questions last period
    module O  = Bᵇ.Given solve

  ----------------------------------------------------------------------
  -- 2. A certificate with a number ends it.

  Knows : Client → Set
  Knows c = meets (best c) ≡ true

  private
    next-knows : (rs : List R) (s : L × C) (k : Limits) (b : Bool) (u : meets k ≡ b) → meets k ≡ true → Knows (next-if rs s k b u)
    next-knows rs s k true  u m = u
    next-knows rs s k false u m = differ (trans (sym m) u)

    checked-knows : (t : L) (c : C) (k : Limits) {v : Nat} → number-of c ≡ just v → meets (narrower k (bounds-with (t , c))) ≡ true
    checked-knows t c k {v} e = subst (λ m → meets (narrower k (limits-with m (bounds t))) ≡ true) (sym e) (one-number k v)

    go-knows : (rs : List R) (t : L) (c : C) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) (s : Next (t , c)) {v : Nat} → number-of c ≡ just v → Knows (go rs (t , c) k d u s)
    go-knows rs t c k d u none          e = next-knows rs (t , c) (narrower k (bounds-with (t , c))) _ refl (checked-knows t c k e)
    go-knows rs t c k d u (found q _ o) e = differ (trans (sym o) (cong (λ m → unless-known m (ask t q)) e))

  onward-knows : (rs : List R) (qs : List Q) (t : L) (c : C) (k : Limits) (d : Maybe Nat) (u : meets k ≡ false) {v : Nat} → number-of c ≡ just v → Knows (onward rs qs (t , c) k d u)
  onward-knows rs qs t c k nothing        u e = go-knows rs t c k nothing u (search (t , c) qs) e
  onward-knows rs qs t c k (just (suc d)) u e = go-knows rs t c k (just d) u (search (t , c) qs) e
  onward-knows rs qs t c k (just zero)    u e = by _ refl
    where
    k′ = narrower k (bounds-with (t , c))
    by : (b : Bool) (u′ : meets k′ ≡ b) → Knows (check-if rs qs (t , c) k′ b u′)
    by true  u′ = u′
    by false u′ = differ (trans (sym (checked-knows t c k e)) u′)

  opened-knows : (rs : List R) (t : L) (c : C) {v : Nat} → number-of c ≡ just v → Knows (opened rs (t , c))
  opened-knows rs t c {v} e = next-knows rs (t , c) (bounds-with (t , c)) _ refl (subst (λ m → meets (limits-with m (bounds t)) ≡ true) (sym e) (to-true v v (≤-refl v)))

  -- What a client is worth as a stop: if its certificate has a number, it knows the number.
  Stops : Client → Set
  Stops c = {v : Nat} → number-of (snd (ledger-of c)) ≡ just v → Knows c

  private
    -- Either the certificate has a number already, or it has none and nothing is claimed.
    stops-if : (c : Client) (s : L × C) → ledger-of c ≡ s → ({v : Nat} → number-of (snd s) ≡ just v → Knows c) → Stops c
    stops-if c _ refl h = h

  opened-stops : (rs : List R) (t : L) (c : C) → Stops (opened rs (t , c))
  opened-stops rs t c = stops-if (opened rs (t , c)) (t , c)
    (Keeps.next-keeps ask-with bounds-with questions-with last-with period (λ s _ → s ≡ (t , c)) (λ _ _ p → p) rs (t , c) (bounds-with (t , c)) refl) (opened-knows rs t c)

  stops : (a : Nat) (c : Client) → Stops c → Stops (fst (resume a c))
  stops a       (done _ _)                  h = h
  stops zero    (waiting _ _ _ _ _ _ _ _)   h = h
  stops (suc a) (waiting (t , c) k d q qs rs u o) h = stops a (onward rs qs (solve-with (t , c) q) k d u)
    (stops-if (onward rs qs (solve-with (t , c) q) k d u) (solve-with (t , c) q) (onward-ledger ask-with bounds-with questions-with last-with period solve-with rs qs (solve-with (t , c) q) k d u)
      (onward-knows rs qs (fst (solve-with (t , c) q)) (snd (solve-with (t , c) q)) k d u))

  ----------------------------------------------------------------------
  -- 3. A client that is done

  private
    none-of-the-rest : (t : L) (c : C) → number-of c ≡ nothing → (qs rs : List Q) → NoneAsked ask-with bounds-with questions-with last-with period (t , c) (or-worth t qs rs) →
                       NoneAsked ask bounds questions last period t rs
    none-of-the-rest t c e []       rs h = plain rs h
      where
      plain : (rs : List Q) → NoneAsked ask-with bounds-with questions-with last-with period (t , c) rs → NoneAsked ask bounds questions last period t rs
      plain []       _        = tt
      plain (r ∷ rs) (h , hs) = trans (cong (λ m → unless-known m (ask t r)) (sym e)) h , plain rs hs
    none-of-the-rest t c e (q ∷ qs) rs h = by (ask t q) refl h
      where
      by : (b : Bool) → ask t q ≡ b → NoneAsked ask-with bounds-with questions-with last-with period (t , c) (choose b (q ∷ qs) (or-worth t qs rs)) → NoneAsked ask bounds questions last period t rs
      by true  o (f , _) = differ (trans (sym o) (trans (cong (λ m → unless-known m (ask t q)) (sym e)) f))
      by false o h       = none-of-the-rest t c e qs rs h

  -- It knows the number, or nothing that the certificate asks for is worth a solve.
  Finished : Client → Set
  Finished c@(done (t , p) _)          = Knows c ⊎ ((number-of p ≡ nothing) × NoneAsked ask bounds questions last period t (asks-for p))
  Finished (waiting _ _ _ _ _ _ _ _)   = ⊤

  finished : (rs : List R) (t : L) (c : C) (a : Nat) → Finished (fst (resume a (opened rs (t , c))))
  finished rs t c a = by (fst (resume a c₀)) (resume-complete ask-with bounds-with questions-with last-with period solve-with a c₀ (opened-complete ask-with bounds-with questions-with last-with period rs (t , c)))
                         (stops a c₀ (opened-stops rs t c))
    where
    c₀ = opened rs (t , c)
    by : (c : Client) → Complete ask-with bounds-with questions-with last-with period c → Stops c → Finished c
    by (waiting _ _ _ _ _ _ _ _) _       _ = tt
    by (done _ _)                (inl m) _ = inl m
    by (done (t , p) k)          (inr n) h = with-number (number-of p) refl
      where
      with-number : (m : Maybe Nat) → number-of p ≡ m → Finished (done (t , p) k)
      with-number (just _) e = inl (h e)
      with-number nothing  e = inr (e , none-of-the-rest t p e (last t) (asks-for p) n)

  ----------------------------------------------------------------------
  -- 4. Beside the client without the certificate

  -- Both wait with the same question and the same ledger.
  InStep : B.Client → Client → Set
  InStep (B.done _ _)                 _                                        = ⊥
  InStep (B.waiting _ _ _ _ _ _ _ _)  (done _ _)                               = ⊥
  InStep (B.waiting t k d q qs rs _ _) (waiting (t′ , _) k′ d′ q′ qs′ rs′ _ _) = (t ≡ t′) × ((k ⊒ k′) × ((d ≡ d′) × ((q ≡ q′) × ((qs ≡ qs′) × (rs ≡ rs′)))))

  Over : B.Client → Client → Set
  Over (B.done _ k)                c = k ⊒ best c
  Over (B.waiting _ _ _ _ _ _ _ _) c = ⊥

  -- Or the first one is done, or the second one knows the number.
  Beside : B.Client → Client → Set
  Beside c c′ = InStep c c′ ⊎ (Over c c′ ⊎ Knows c′)

  private
    module Keep (k : Limits) = Keeps ask-with bounds-with questions-with last-with period (λ _ k′ → k ⊒ k′)
                                 (λ s k′ p → ⊒-trans k k′ (narrower k′ (bounds-with s)) p (narrower-is k′ (bounds-with s)))

    -- The same question is found, as long as there is no number.
    Alike : (t : L) (c : C) → B.Next t → Next (t , c) → Set
    Alike t c B.none           none             = ⊤
    Alike t c B.none           (found _ _ _)    = ⊥
    Alike t c (B.found _ _ _)  none             = ⊥
    Alike t c (B.found q qs _) (found q′ qs′ _) = (q ≡ q′) × (qs ≡ qs′)

    module _ (t : L) (c : C) (e : number-of c ≡ nothing) where

      asks-same : (q : Q) → ask-with (t , c) q ≡ ask t q
      asks-same q = cong (λ m → unless-known m (ask t q)) e

      mutual

        search-same : (qs : List Q) → Alike t c (B.search t qs) (search (t , c) qs)
        search-same []       = tt
        search-same (q ∷ qs) = search-if-same q qs _ _ refl refl

        search-if-same : (q : Q) (qs : List Q) (b b′ : Bool) (o : ask t q ≡ b) (o′ : ask-with (t , c) q ≡ b′) → Alike t c (B.search-if t q qs b o) (search-if (t , c) q qs b′ o′)
        search-if-same q qs true  true  o o′ = refl , refl
        search-if-same q qs false false o o′ = search-same qs
        search-if-same q qs true  false o o′ = differ (trans (sym o) (trans (sym (asks-same q)) o′))
        search-if-same q qs false true  o o′ = differ (trans (sym o′) (trans (asks-same q) o))

      checkpoint : (k k′ : Limits) → k ⊒ k′ → narrower k (bounds t) ⊒ narrower k′ (bounds-with (t , c))
      checkpoint k k′ p = subst (λ m → narrower k (bounds t) ⊒ narrower k′ (limits-with m (bounds t))) (sym e) (narrower-both k k′ (bounds t) (bounds t) p (⊒-refl (bounds t)))

      -- With the last source: the first client is over if it finds nothing, and then the second one goes on alone.
      finish-beside : (k k′ : Limits) → k ⊒ k′ → (u : meets k ≡ false) (u′ : meets k′ ≡ false) (qs rs : List Q) →
                      Beside (Bᵇ.finish t k u (B.search t qs)) (finish (t , c) k′ u′ (search (t , c) (or-worth t qs rs)))
      finish-beside k k′ p u u′ []       rs = inr (inl (Keep.finish-keeps k (t , c) k′ u′ (search (t , c) rs) p))
      finish-beside k k′ p u u′ (q ∷ qs) rs = by (ask t q) refl
        where
        by : (b : Bool) (o : ask t q ≡ b) → Beside (Bᵇ.finish t k u (B.search-if t q qs b o)) (finish (t , c) k′ u′ (search (t , c) (choose b (q ∷ qs) (or-worth t qs rs))))
        by false o = finish-beside k k′ p u u′ qs rs
        by true  o = found-too (search-if-same q qs true _ o refl)
          where
          found-too : Alike t c (B.found q qs o) (search (t , c) (q ∷ qs)) → Beside (B.waiting t k period q qs [] u o) (finish (t , c) k′ u′ (search (t , c) (q ∷ qs)))
          found-too h with search (t , c) (q ∷ qs)
          found-too ()            | none
          found-too (refl , refl) | found _ _ _ = inl (refl , p , refl , refl , refl , refl)

      mutual

        next-beside : (rs : List R) (k k′ : Limits) → k ⊒ k′ → (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k′ ≡ b′) → Beside (Bᵇ.next-if rs t k b u) (next-if rs (t , c) k′ b′ u′)
        next-beside rs       k k′ p true  b′    u u′ = inr (inl (Keep.next-if-keeps k rs (t , c) k′ b′ u′ p))
        next-beside rs       k k′ p false true  u u′ = inr (inr u′)
        next-beside []       k k′ p false false u u′ = finish-beside k k′ p u u′ (last t) (asks-for c)
        next-beside (r ∷ rs) k k′ p false false u u′ = go-beside rs k k′ p period u u′ _ _ (search-same (questions r t))

        go-beside : (rs : List R) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) (s : B.Next t) (s′ : Next (t , c)) → Alike t c s s′ →
                    Beside (Bᵇ.go rs t k d u s) (go rs (t , c) k′ d u′ s′)
        go-beside rs k k′ p d u u′ B.none          none          h       = next-beside rs (narrower k (bounds t)) (narrower k′ (bounds-with (t , c))) (checkpoint k k′ p) _ _ refl refl
        go-beside rs k k′ p d u u′ B.none          (found _ _ _) ()
        go-beside rs k k′ p d u u′ (B.found _ _ _) none          ()
        go-beside rs k k′ p d u u′ (B.found _ _ _) (found _ _ _) (g , h) = inl (refl , p , refl , g , h , refl)

      check-beside : (rs : List R) (qs : List Q) (k k′ : Limits) → k ⊒ k′ → (b b′ : Bool) (u : meets k ≡ b) (u′ : meets k′ ≡ b′) → Beside (Bᵇ.check-if rs qs t k b u) (check-if rs qs (t , c) k′ b′ u′)
      check-beside rs qs k k′ p true  b′    u u′ = inr (inl (Keep.check-keeps k rs qs (t , c) k′ b′ u′ p))
      check-beside rs qs k k′ p false true  u u′ = inr (inr u′)
      check-beside rs qs k k′ p false false u u′ = go-beside rs k k′ p period u u′ _ _ (search-same qs)

      onward-beside : (rs : List R) (qs : List Q) (k k′ : Limits) → k ⊒ k′ → (d : Maybe Nat) (u : meets k ≡ false) (u′ : meets k′ ≡ false) → Beside (Bᵇ.onward rs qs t k d u) (onward rs qs (t , c) k′ d u′)
      onward-beside rs qs k k′ p nothing        u u′ = go-beside rs k k′ p nothing u u′ _ _ (search-same qs)
      onward-beside rs qs k k′ p (just (suc d)) u u′ = go-beside rs k k′ p (just d) u u′ _ _ (search-same qs)
      onward-beside rs qs k k′ p (just zero)    u u′ = check-beside rs qs (narrower k (bounds t)) (narrower k′ (bounds-with (t , c))) (checkpoint k k′ p) _ _ refl refl

    by-number : (c : C) {A : Set} → (number-of c ≡ nothing → A) → ({v : Nat} → number-of c ≡ just v → A) → A
    by-number c {A} f g = by (number-of c) refl
      where
      by : (m : Maybe Nat) → number-of c ≡ m → A
      by nothing  e = f e
      by (just _) e = g e

    opened-beside : (rs : List R) (t : L) (c : C) → Beside (Bᵇ.opened rs t) (opened rs (t , c))
    opened-beside rs t c = by-number c
      (λ e → next-beside t c e rs (bounds t) (bounds-with (t , c)) (subst (λ m → bounds t ⊒ limits-with m (bounds t)) (sym e) (⊒-refl (bounds t))) _ _ refl refl)
      (λ e → inr (inr (opened-knows rs t c e)))

    -- What is over stays so, and a known number too.
    settled : (a : Nat) (c : B.Client) (c′ : Client) → Over c c′ ⊎ Knows c′ → Beside (fst (O.resume a c)) (fst (resume a c′))
    settled a (B.done t k)                c′ (inl p) = inr (inl (⊒-trans k (best c′) (best (fst (resume a c′))) p (nested ask-with bounds-with questions-with last-with period solve-with a c′)))
    settled a (B.waiting _ _ _ _ _ _ _ _) c′ (inl ())
    settled a c                           c′ (inr m) = inr (inr (subst (λ w → meets (best (fst w)) ≡ true) (sym (done-if-known ask-with bounds-with questions-with last-with period solve-with c′ m a)) m))

    stays-beside : (a : Nat) (c : B.Client) (c′ : Client) → Beside c c′ → Beside (fst (O.resume a c)) (fst (resume a c′))
    stays-beside a       c                            c′                          (inr r)  = settled a c c′ r
    stays-beside a       (B.done _ _)                 c′                          (inl ())
    stays-beside a       (B.waiting _ _ _ _ _ _ _ _)  (done _ _)                  (inl ())
    stays-beside zero    (B.waiting _ _ _ _ _ _ _ _)  (waiting _ _ _ _ _ _ _ _)   (inl r)  = inl r
    stays-beside (suc a) (B.waiting t k d q qs rs u o) (waiting (.t , c) k′ .d .q .qs .rs u′ o′) (inl (refl , p , refl , refl , refl , refl)) =
      stays-beside a (Bᵇ.onward rs qs (solve t q) k d u) (onward rs qs (solve t q , c′) k′ d u′)
        (by-number c′ (λ e → onward-beside (solve t q) c′ e rs qs k k′ p d u u′) (λ e → inr (inr (onward-knows rs qs (solve t q) c′ k′ d u′ e))))
      where
      c′ = advance (solve t q) c

  -- With the same solves. If the second client knows the number, that lies within the first limits.
  never-behind : (rs : List R) (t : L) (c : C) (a u : Nat) → let k = B.best (fst (O.resume a (Bᵇ.opened rs t))) ; k′ = best (fst (resume a (opened rs (t , c)))) in
                 (lowest k ≤ u) × (u ≤ highest k) → (lowest k′ ≤ u) × (u ≤ highest k′) → k ⊒ k′
  never-behind rs t c a u (l , h) (l′ , h′) = by (fst (O.resume a (Bᵇ.opened rs t))) (fst (resume a (opened rs (t , c)))) (stays-beside a (Bᵇ.opened rs t) (opened rs (t , c)) (opened-beside rs t c)) l h l′ h′
    where
    by : (c : B.Client) (c′ : Client) → Beside c c′ → lowest (B.best c) ≤ u → u ≤ highest (B.best c) → lowest (best c′) ≤ u → u ≤ highest (best c′) → B.best c ⊒ best c′
    by (B.done _ _)                c′                        (inl ())
    by (B.waiting _ _ _ _ _ _ _ _) (done _ _)                (inl ())
    by (B.waiting _ _ _ _ _ _ _ _) (waiting _ _ _ _ _ _ _ _) (inl (_ , p , _)) l h l′ h′ = p
    by (B.done _ _)                c′ (inr (inl p)) l h l′ h′ = p
    by (B.waiting _ _ _ _ _ _ _ _) c′ (inr (inl ()))
    by c c′ (inr (inr m)) l h l′ h′ = ≤-trans (lowest k) u (lowest k′) l (≤-trans u (highest k′) (lowest k′) h′ meet)
                                    , ≤-trans (highest k′) (lowest k′) (highest k) meet (≤-trans (lowest k′) u (highest k) l′ h)
      where
      k    = B.best c
      k′   = best c′
      meet = if-true (highest k′) (lowest k′) m
