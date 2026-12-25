{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA17B, a client that asks for some answers and then for more. Its requests are
-- CA14G's with smaller quotas (`convert`), and give the same chunks as those. So all that
-- CA14G proves of a client holds here. The other way, `stretched` says how large a quota
-- does what r transitions did before: at most twice as many.
module CA17B.Asked where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst; _≅_)
open import Kics.Runtime
open import CA10E.Budgets using (≤-trans)
open import CA11F.Machine using (Item; item; onto; length)
open import CA11F.Work using (cost)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Rounds using (Empty)
import CA14G.Demand as D
open import CA17B.Machine
open import CA17B.Same

private variable
  A : Set
  v : A

closedˢ : Search A → Keep.Search A
closedˢ (search′ g σ) = Keep.search′ g (closed σ)

liftˢ : Keep.Search A → Search A
liftˢ (Keep.search′ g σ) = search′ g (lift σ)

ticks : (Nat → Nat) → Nat → Search A → Search A
ticks grow zero    s = s
ticks grow (suc q) s = ticks grow q (tick grow s)

------------------------------------------------------------------------
-- From this search to CA14G's: the transitions that count there

counted : State A → Nat → Nat
counted (searching _ _ _)   c = suc c
counted (opening _ _ _ _ _) c = c

converted : (Nat → Nat) → Nat → Search A → Nat
converted grow zero    s = zero
converted grow (suc q) s = counted (now′ s) (converted grow q (tick grow s))

converted≤ : (grow : Nat → Nat) (q : Nat) (s : Search A) → converted grow q s ≤ q
converted≤ grow zero    s                              = tt
converted≤ grow (suc q) s@(search′ g (searching _ _ _))   = converted≤ grow q (tick grow s)
converted≤ grow (suc q) s@(search′ g (opening _ _ _ _ _)) = ≤-suc (converted grow q (tick grow s)) q (converted≤ grow q (tick grow s))

ticks-closed : (grow : Nat → Nat) (q : Nat) (s : Search A) → closedˢ (ticks grow q s) ≡ D.ticks grow (converted grow q s) (closedˢ s)
ticks-closed grow zero    s                                                      = refl
ticks-closed grow (suc q) s@(search′ g (searching vs [] []))                     = ticks-closed grow q s
ticks-closed grow (suc q) s@(search′ g (searching vs [] (waits _ _ _ _ ∷ _)))    = ticks-closed grow q (tick grow s)
ticks-closed grow (suc q) s@(search′ g (searching vs (item _ _ _ ∷ _) _))        = ticks-closed grow q (tick grow s)
ticks-closed grow (suc q) s@(search′ g (opening h vs (waits _ _ _ _ ∷ ws) i k))  = ticks-closed grow q (tick grow s)
ticks-closed grow (suc q) s@(search′ g (opening h vs [] i k))                    = ticks-closed grow q (tick grow s)

ask-closed : (grow : Nat → Nat) (k q : Nat) (s : Search A) → closedˢ (ask grow k q s) ≡ Keep.ask grow k (converted grow q s) (closedˢ s)
ask-closed grow zero    q       s                                                      = refl
ask-closed grow (suc k) zero    s                                                      = refl
ask-closed grow (suc k) (suc q) s@(search′ g (searching vs [] []))                     = refl
ask-closed grow (suc k) (suc q) s@(search′ g (searching vs [] (waits _ _ _ _ ∷ _)))    = ask-closed grow (suc k) q (tick grow s)
ask-closed grow (suc k) (suc q) s@(search′ g (searching vs (item _ _ t ∷ _) _))        = ask-closed grow (Keep.still t k) q (tick grow s)
ask-closed grow (suc k) (suc q) s@(search′ g (opening h vs (waits _ _ _ _ ∷ ws) i j))  = ask-closed grow (suc k) q (tick grow s)
ask-closed grow (suc k) (suc q) s@(search′ g (opening h vs [] i j))                    = ask-closed grow (suc k) q (tick grow s)

------------------------------------------------------------------------
-- A client's requests, as in CA14G.Demand

opening-search : Nat → Nat → Decisions → Tree A → Search A
opening-search n g δ t = search′ g (start n δ t)

without′ : Search A → Search A
without′ (search′ g σ) = search′ g (without σ)

requests : (Nat → Nat) → List (Nat × Nat) → Search A → List (List A) × Search A
requests grow []             s = [] , s
requests grow ((k , q) ∷ qs) s = (fst (collect (now′ a)) ∷ fst r) , snd r
  where
  a = ask grow k q s
  r = requests grow qs (without′ a)

convert : (Nat → Nat) → List (Nat × Nat) → Search A → List (Nat × Nat)
convert grow []             s = []
convert grow ((k , q) ∷ qs) s = (k , converted grow q s) ∷ convert grow qs (without′ (ask grow k q s))

private
  held-closed : (s : Search A) → latest (now′ s) ≡ Keep.latest (Keep.now′ (closedˢ s))
  held-closed (search′ g (searching vs k ws))   = refl
  held-closed (search′ g (opening h vs ws i k)) = refl

  emptied : Keep.Search A → Keep.Search A
  emptied s = Keep.search′ (Keep.gap s) (snd (Keep.collect (Keep.now′ s)))

  without-closed : (s : Search A) → closedˢ (without′ s) ≡ emptied (closedˢ s)
  without-closed (search′ g (searching vs k ws))   = refl
  without-closed (search′ g (opening h vs ws i k)) = refl

  _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  refl ∷≡ refl = refl

-- Chunk for chunk, and what is left.
same-chunks : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A)
            → (fst (requests grow qs s) ≡ fst (D.requests grow (convert grow qs s) (closedˢ s)))
            × (closedˢ (snd (requests grow qs s)) ≡ snd (D.requests grow (convert grow qs s) (closedˢ s)))
same-chunks grow []             s = refl , refl
same-chunks grow ((k , q) ∷ qs) s =
  (cong (λ vs → onto vs []) (trans (held-closed a) (cong (λ s → Keep.latest (Keep.now′ s)) e)) ∷≡ trans (fst r) (cong (λ s → fst (D.requests grow cs s)) f)) ,
  trans (snd r) (cong (λ s → snd (D.requests grow cs s)) f)
  where
  a = ask grow k q s
  e = ask-closed grow k q s
  cs = convert grow qs (without′ a)
  f = trans (without-closed a) (cong emptied e)
  r = same-chunks grow qs (without′ a)

module _ {A : Set} (grow : Nat → Nat) (n g : Nat) (δ : Decisions) (t : Tree A) (qs : List (Nat × Nat)) where

  private
    end = snd (requests grow qs (opening-search n g δ t))
    out = D.given (fst (requests grow qs (opening-search n g δ t)))
    same = same-chunks grow qs (opening-search n g δ t)
    out≡ = cong D.given (fst same)
    end≡ = cong Keep.now′ (snd same)
    old = D.requests grow (convert grow qs (opening-search n g δ t)) (D.opening n g δ t)

  -- At any time, also in the middle of a raise.
  accounted : {v : A} → (v ∈ out) ⊎ D.Behind (closed (now′ end)) v ≅ Derivation δ t v
  accounted {v} = subst (λ σ → (v ∈ out) ⊎ D.Behind σ v ≅ Derivation δ t v) (sym end≡)
    (subst (λ vs → (v ∈ vs) ⊎ D.Behind (Keep.now′ (snd old)) v ≅ Derivation δ t v) (sym out≡) (D.accounted grow n g δ t (convert grow qs (opening-search n g δ t))))

  -- The search says `exhausted` only at an end that is one: then the client has every answer once.
  complete : Empty (latest (now′ end)) → phase (now′ end) ≡ over exhausted → {v : A} → v ∈ out ≅ Derivation δ t v
  complete e p {v} = subst (λ vs → v ∈ vs ≅ Derivation δ t v) (sym out≡)
    (D.complete grow n g δ t (convert grow qs (opening-search n g δ t)) (subst (λ σ → Empty (Keep.latest σ)) end≡ (subst Empty (held-closed end) e))
      (subst D.Done end≡ (at-end (now′ end) p)))
    where
    Over : Phase → Set
    Over (over exhausted) = ⊤
    Over _                = ⊥
    at-end : (σ : State A) → phase σ ≡ over exhausted → D.Done (closed σ)
    at-end (searching vs [] [])          p = tt , tt
    at-end (searching vs [] (_ ∷ _))     p = ⊥-elim (subst Over (sym p) tt)
    at-end (searching vs (_ ∷ _) ws)     p = ⊥-elim (subst Over (sym p) tt)
    at-end (opening h vs ws i k)         p = ⊥-elim (subst Over (sym p) tt)

------------------------------------------------------------------------
-- From CA14G's search to this one: a raise with m waiting choices takes m + 1

price : Keep.State A → Nat
price (Keep.state _ []      ws) = suc (length ws)
price (Keep.state _ (_ ∷ _) _)  = 1

stretched : (Nat → Nat) → Nat → Keep.Search A → Nat
stretched grow zero    s = zero
stretched grow (suc r) s = price (Keep.now′ s) + stretched grow r (Keep.tick grow s)

private
  through : (grow : Nat → Nat) (q g h : Nat) (vs : List A) (ws : List (Waiting A)) (i : Item A) (k : List (Item A))
          → ticks grow (suc (length ws) + q) (search′ g (opening h vs ws i k)) ≡ ticks grow q (search′ g (searching vs (Keep.opened h ws (i ∷ k)) []))
  through grow q g h vs []                   i k = refl
  through grow q g h vs (waits _ _ _ _ ∷ ws) i k = through grow q g h vs ws _ _

  asked-through : (grow : Nat → Nat) (j q g h : Nat) (vs : List A) (ws : List (Waiting A)) (i : Item A) (k : List (Item A))
                → ask grow (suc j) (suc (length ws) + q) (search′ g (opening h vs ws i k)) ≡ ask grow (suc j) q (search′ g (searching vs (Keep.opened h ws (i ∷ k)) []))
  asked-through grow j q g h vs []                   i k = refl
  asked-through grow j q g h vs (waits _ _ _ _ ∷ ws) i k = asked-through grow j q g h vs ws _ _

ticks-stretched : (grow : Nat → Nat) (r : Nat) (s : Keep.Search A) → ticks grow (stretched grow r s) (liftˢ s) ≡ liftˢ (D.ticks grow r s)
ticks-stretched grow zero    s                                                           = refl
ticks-stretched grow (suc r) s@(Keep.search′ g (Keep.state vs [] []))                    = ticks-stretched grow r s
ticks-stretched grow (suc r) s@(Keep.search′ g (Keep.state vs [] (waits δ i l u ∷ ws)))  = trans (through grow _ (grow g) g vs ws _ _) (ticks-stretched grow r (Keep.tick grow s))
ticks-stretched grow (suc r) s@(Keep.search′ g (Keep.state vs (item _ _ _ ∷ _) _))       = ticks-stretched grow r (Keep.tick grow s)

-- With the longer quota a request gives what it gave before.
ask-stretched : (grow : Nat → Nat) (k r : Nat) (s : Keep.Search A) → ask grow k (stretched grow r s) (liftˢ s) ≡ liftˢ (Keep.ask grow k r s)
ask-stretched grow zero    r       s                                                          = refl
ask-stretched grow (suc k) zero    s                                                          = refl
ask-stretched grow (suc k) (suc r) s@(Keep.search′ g (Keep.state vs [] []))                   = refl
ask-stretched grow (suc k) (suc r) s@(Keep.search′ g (Keep.state vs [] (waits δ i l u ∷ ws))) = trans (asked-through grow k _ (grow g) g vs ws _ _) (ask-stretched grow (suc k) r (Keep.tick grow s))
ask-stretched grow (suc k) (suc r) s@(Keep.search′ g (Keep.state vs (item _ _ t ∷ _) _))      = ask-stretched grow (Keep.still t k) r (Keep.tick grow s)

-- A choice that waits was put off by a transition of its own, and is opened once. So all
-- raises together add no more transitions than there were, and those for what waited already.
private
  double : Nat → Nat → Nat
  double zero    m = m
  double (suc r) m = suc (suc (double r m))

  double-suc : (r m : Nat) → double r (suc m) ≡ suc (double r m)
  double-suc zero    m = refl
  double-suc (suc r) m = cong (λ n → suc (suc n)) (double-suc r m)

  double-+ : (r m : Nat) → double r m ≡ (r + r) + m
  double-+ zero    m = refl
  double-+ (suc r) m = cong suc (trans (cong suc (double-+ r m)) (cong (_+ m) (sym (+-suc r r))))
    where
    +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
    +-suc zero    n = refl
    +-suc (suc m) n = cong suc (+-suc m n)

  double-mono : (r m n : Nat) → m ≤ n → double r m ≤ double r n
  double-mono zero    m n p = p
  double-mono (suc r) m n p = double-mono r m n p

  double-0 : (r m x : Nat) → x ≤ double r 0 → m + x ≤ double r m
  double-0 r zero    x p = p
  double-0 r (suc m) x p = subst (suc (m + x) ≤_) (sym (double-suc r m)) (double-0 r m x p)

  waits-more  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A)) → length (Keep.later (Keep.advance vs ws n δ t k)) ≤ suc (length ws)
  waits-moreC : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A)) → length (Keep.later (Keep.advanceC d vs ws n δ i l r k)) ≤ suc (length ws)
  waits-more vs ws n δ (ret _)        k = ≤-suc (length ws) _ (≤-refl (length ws))
  waits-more vs ws n δ (choice i l r) k = waits-moreC (decided i δ) vs ws n δ i l r k
  waits-more vs ws n δ fail           k = ≤-suc (length ws) _ (≤-refl (length ws))
  waits-moreC (just false) vs ws n       δ i l r k = ≤-suc (length ws) _ (≤-refl (length ws))
  waits-moreC (just true)  vs ws n       δ i l r k = ≤-suc (length ws) _ (≤-refl (length ws))
  waits-moreC nothing      vs ws zero    δ i l r k = ≤-refl (length ws)
  waits-moreC nothing      vs ws (suc n) δ i l r k = ≤-suc (length ws) _ (≤-refl (length ws))

  stretched≤′ : (grow : Nat → Nat) (r : Nat) (s : Keep.Search A) → stretched grow r s ≤ double r (length (Keep.later (Keep.now′ s)))
  stretched≤′ grow zero    s                                                = tt
  stretched≤′ grow (suc r) s@(Keep.search′ g (Keep.state vs [] []))         = ≤-suc (stretched grow r s) _ (stretched≤′ grow r s)
  stretched≤′ grow (suc r) s@(Keep.search′ g (Keep.state vs [] ws@(_ ∷ _))) = ≤-suc (length ws + stretched grow r (Keep.tick grow s)) _ (double-0 r (length ws) _ (stretched≤′ grow r (Keep.tick grow s)))
  stretched≤′ grow (suc r) s@(Keep.search′ g (Keep.state vs (item n δ t ∷ k) ws)) =
    ≤-trans (stretched grow r s₁) (double r (length (Keep.later (Keep.now′ s₁)))) (suc (double r (length ws))) (stretched≤′ grow r s₁)
      (subst (double r (length (Keep.later (Keep.now′ s₁))) ≤_) (double-suc r (length ws)) (double-mono r _ _ (waits-more vs ws n δ t k)))
    where s₁ = Keep.tick grow s

stretched≤ : (grow : Nat → Nat) (r : Nat) (s : Keep.Search A) → stretched grow r s ≤ (r + r) + length (Keep.later (Keep.now′ s))
stretched≤ grow r s = subst (stretched grow r s ≤_) (double-+ r _) (stretched≤′ grow r s)

-- So no answer is out of reach here either: all up to a price f are found after at most
-- twice the transitions of a search with some limit m ≥ f, and two for each new round.
in-reach : (grow : Nat → Nat) (δ : Decisions) (t : Tree A) (n g f : Nat)
         → Σ Nat λ m → Σ Nat λ r → Σ Nat λ q → (f ≤ m) × ((r ≤ f) × ((q ≤ ((cost m δ t + r) + (cost m δ t + r)) + 0) × D.Reached grow δ t m (closedˢ (ticks grow q (opening-search n g δ t)))))
in-reach grow δ t n g f with D.in-reach grow δ t n g f
... | m , r , p , p′ , h = m , r , stretched grow (cost m δ t + r) s , p , p′ , stretched≤ grow (cost m δ t + r) s ,
      subst (λ s → D.Reached grow δ t m (closedˢ s)) (sym (ticks-stretched grow (cost m δ t + r) s)) h
  where s = D.opening n g δ t
