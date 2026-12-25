{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18F and the older compressed search, CA17D's, which opens all waiting choices in
-- one transition. That one counts differently, so the quotas must be translated: from
-- microsteps to its transitions with `converted`, and back with `stretched`. The bound of
-- the way back names the choices that wait at the beginning.
module CA18F.Atomic where

open import Kics.Base
open import Kics.Bag using (cong; trans; sym; subst; _≅_; iso; _∘≅_; to; from; from-to; to-from)
open import Kics.Runtime
open import Agda.Builtin.Nat using (_-_)
open import CA11C.Compressed using (put)
open import CA11F.Machine using (onto; length)
open import CA11F.Work using (cost)
open import CA14G.Machine using (module Keep)
open import CA14G.Rounds using (Empty)
import CA14G.Demand as D
import CA17B.Machine as B
import CA17B.Same as BS
import CA17B.Asked as BA
import CA17D.Machine as C
import CA17D.Client as CC
open import CA17D.Same as Old using (_≈ˢ_)
open import CA18F.Machine
open import CA18F.Replies using (Reply; chunk)
open import CA18F.Same

private variable
  A : Set

-- What is half open, finished in thought.
closed : State A → C.State A
closed (searching vs k ws)   = C.state vs k ws
closed (opening g vs ws i k) = C.state vs (C.opened g ws (i ∷ k)) []

closedˢ : Search A → C.Search A
closedˢ (search′ g σ) = C.search′ g (closed σ)

liftˢ : C.Search A → Search A
liftˢ (C.search′ g σ) = search′ g (lift σ)

------------------------------------------------------------------------
-- Pauses inside one round

pause : (p q : Nat) (σ : State A) → resume q (resume p σ) ≡ resume (p + q) σ
pause zero    q       σ                         = refl
pause (suc p) zero    (searching _ [] _)        = refl
pause (suc p) (suc q) (searching _ [] _)        = refl
pause (suc p) q       σ@(searching _ (_ ∷ _) _) = pause p q (step σ)
pause (suc p) q       σ@(opening _ _ _ _ _)     = pause p q (step σ)

to-open : State A → Nat
to-open (searching _ _ _)    = zero
to-open (opening _ _ ws _ _) = suc (length ws)

-- The transfer comes first, and only what is left of the quota is transitions of the round.
resume-closed : (q : Nat) (σ : State A) → closed (resume q σ) ≡ C.resume (q - to-open σ) (closed σ)
resume-closed zero    (searching _ _ _)                      = refl
resume-closed zero    (opening _ _ _ _ _)                    = refl
resume-closed (suc q) (searching _ [] _)                     = refl
resume-closed (suc q) σ@(searching _ (_ ∷ _) _)              = resume-closed q (step σ)
resume-closed (suc q) σ@(opening _ _ (waits _ _ _ _ ∷ _) _ _) = resume-closed q (step σ)
resume-closed (suc q) σ@(opening _ _ [] _ _)                 = resume-closed q (step σ)

private
  within : (r : Nat) (σ : C.State A) → resume r (lift σ) ≡ lift (C.resume r σ)
  within zero    σ                                = refl
  within (suc r) (C.state vs [] ws)               = refl
  within (suc r) (C.state vs (item n t x ∷ k) ws) = within r (C.advance vs ws n t x k)

  opens : (g : Nat) (vs : List A) (ws : List (Waiting A)) (i : Item A) (k : List (Item A)) (r : Nat)
        → resume (suc (length ws) + r) (opening g vs ws i k) ≡ resume r (searching vs (C.opened g ws (i ∷ k)) [])
  opens g vs []                   i k r = refl
  opens g vs (waits _ _ _ _ ∷ ws) i k r = opens g vs ws _ _ r

-- With m choices waiting, the raise and m microsteps are the raise in one step.
raised : (g r : Nat) (σ : C.State A) → Empty (C.now σ) → resume (length (C.later σ) + r) (raise g (lift σ)) ≡ lift (C.resume r (C.raise g σ))
raised g r σ@(C.state vs [] [])                  d = within r σ
raised g r (C.state vs [] (waits t i l u ∷ ws)) d = trans (opens g vs ws first (second ∷ []) r) (within r (C.state vs (C.opened g ws (first ∷ second ∷ [])) []))
  where
  first  = item g (put i false t) l
  second = item g (put i true t) u

-- A pause at any p microsteps: before the last choice, just after it, or later in the round.
interrupted : (g p q r : Nat) (σ : C.State A) → Empty (C.now σ) → p + q ≡ length (C.later σ) + r
            → resume q (resume p (raise g (lift σ))) ≡ lift (C.resume r (C.raise g σ))
interrupted g p q r σ d e = trans (pause p q (raise g (lift σ))) (trans (cong (λ n → resume n (raise g (lift σ))) e) (raised g r σ d))

------------------------------------------------------------------------
-- From microsteps to the older transitions. A microstep of the transfer counts nothing
-- there, except the first, which stands for the whole raise.

counted : State A → Nat → Nat
counted (searching _ _ _)   c = suc c
counted (opening _ _ _ _ _) c = c

converted : (Nat → Nat) → Nat → Search A → Nat
converted grow zero    s = zero
converted grow (suc q) s = counted (now′ s) (converted grow q (tick grow s))

converted≤ : (grow : Nat → Nat) (q : Nat) (s : Search A) → converted grow q s ≤ q
converted≤ grow zero    s                                 = tt
converted≤ grow (suc q) s@(search′ _ (searching _ _ _))   = converted≤ grow q (tick grow s)
converted≤ grow (suc q) s@(search′ _ (opening _ _ _ _ _)) = ≤-suc (converted grow q (tick grow s)) q (converted≤ grow q (tick grow s))

ask-closed : (grow : Nat → Nat) (k q : Nat) (s : Search A) → closedˢ (ask grow k q s) ≡ C.ask grow k (converted grow q s) (closedˢ s)
ask-closed grow zero    q       s                                                     = refl
ask-closed grow (suc k) zero    s                                                     = refl
ask-closed grow (suc k) (suc q) (search′ _ (searching _ [] []))                       = refl
ask-closed grow (suc k) (suc q) s@(search′ _ (searching _ [] (waits _ _ _ _ ∷ _)))    = ask-closed grow (suc k) q (tick grow s)
ask-closed grow (suc k) (suc q) s@(search′ _ (searching _ (item _ _ x ∷ _) _))        = ask-closed grow (Keep.still x k) q (tick grow s)
ask-closed grow (suc k) (suc q) s@(search′ _ (opening _ _ (waits _ _ _ _ ∷ _) _ _))   = ask-closed grow (suc k) q (tick grow s)
ask-closed grow (suc k) (suc q) s@(search′ _ (opening _ _ [] _ _))                    = ask-closed grow (suc k) q (tick grow s)

convert : (Nat → Nat) → List (Nat × Nat) → Search A → List (Nat × Nat)
convert grow []             s = []
convert grow ((k , q) ∷ qs) s = (k , converted grow q s) ∷ convert grow qs (without′ (ask grow k q s))

chunks : List (Reply A) → List (List A)
chunks []       = []
chunks (r ∷ rs) = chunk r ∷ chunks rs

private
  held-closed : (s : Search A) → latest (now′ s) ≡ C.latest (C.now′ (closedˢ s))
  held-closed (search′ _ (searching _ _ _))   = refl
  held-closed (search′ _ (opening _ _ _ _ _)) = refl

  emptied : C.Search A → C.Search A
  emptied s = C.search′ (C.gap s) (snd (C.collect (C.now′ s)))

  without-closed : (s : Search A) → closedˢ (without′ s) ≡ emptied (closedˢ s)
  without-closed (search′ _ (searching _ _ _))   = refl
  without-closed (search′ _ (opening _ _ _ _ _)) = refl

  _∷≡_ : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  refl ∷≡ refl = refl

-- The chunks are the older ones for the translated requests, and what is left is closed
-- to what is left there. The phases can't agree: the older search is never `preparing`.
same-chunks : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A)
            → (chunks (fst (replies grow qs s)) ≡ fst (C.requests grow (convert grow qs s) (closedˢ s)))
            × (closedˢ (snd (replies grow qs s)) ≡ snd (C.requests grow (convert grow qs s) (closedˢ s)))
same-chunks grow []             s = refl , refl
same-chunks grow ((k , q) ∷ qs) s =
  (cong (λ vs → onto vs []) (trans (held-closed a) (cong (λ s → C.latest (C.now′ s)) e)) ∷≡ trans (fst r) (cong (λ s → fst (C.requests grow cs s)) f)) ,
  trans (snd r) (cong (λ s → snd (C.requests grow cs s)) f)
  where
  a = ask grow k q s
  e = ask-closed grow k q s
  cs = convert grow qs (without′ a)
  f = trans (without-closed a) (cong emptied e)
  r = same-chunks grow qs (without′ a)

------------------------------------------------------------------------
-- From the older transitions to microsteps: a raise with m waiting choices is m + 1

price : C.State A → Nat
price (C.state _ []      ws) = suc (length ws)
price (C.state _ (_ ∷ _) _)  = 1

stretched : (Nat → Nat) → Nat → C.Search A → Nat
stretched grow zero    s = zero
stretched grow (suc r) s = price (C.now′ s) + stretched grow r (C.tick grow s)

private
  asked-through : (grow : Nat → Nat) (j q g h : Nat) (vs : List A) (ws : List (Waiting A)) (i : Item A) (k : List (Item A))
                → ask grow (suc j) (suc (length ws) + q) (search′ g (opening h vs ws i k)) ≡ ask grow (suc j) q (search′ g (searching vs (C.opened h ws (i ∷ k)) []))
  asked-through grow j q g h vs []                   i k = refl
  asked-through grow j q g h vs (waits _ _ _ _ ∷ ws) i k = asked-through grow j q g h vs ws _ _

ask-stretched : (grow : Nat → Nat) (k r : Nat) (s : C.Search A) → ask grow k (stretched grow r s) (liftˢ s) ≡ liftˢ (C.ask grow k r s)
ask-stretched grow zero    r       s                                                       = refl
ask-stretched grow (suc k) zero    s                                                       = refl
ask-stretched grow (suc k) (suc r) (C.search′ g (C.state vs [] []))                        = refl
ask-stretched grow (suc k) (suc r) s@(C.search′ g (C.state vs [] (waits _ _ _ _ ∷ ws)))    = trans (asked-through grow k _ (grow g) g vs ws _ _) (ask-stretched grow (suc k) r (C.tick grow s))
ask-stretched grow (suc k) (suc r) s@(C.search′ g (C.state vs (item _ _ x ∷ _) _))         = ask-stretched grow (Keep.still x k) r (C.tick grow s)

-- The price doesn't depend on the kind of store, so CA17B's bound holds here: r
-- transitions are at most 2r microsteps, and one more for each choice that waited already.
private
  price-alike : (σ : C.State A) (ρ : Keep.State A) → σ Old.≈ ρ → price σ ≡ BA.price ρ
  price-alike (C.state _ [] ws)     (Keep.state _ [] us)      (Old.alike _ _ w)  = cong suc (Old.same-waiting ws us w)
  price-alike (C.state _ (_ ∷ _) _) (Keep.state _ (_ ∷ _) _)  e                  = refl
  price-alike (C.state _ [] _)      (Keep.state _ (_ ∷ _) _)  (Old.alike _ () _)
  price-alike (C.state _ (_ ∷ _) _) (Keep.state _ [] _)       (Old.alike _ () _)

  _+≡_ : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  refl +≡ refl = refl

stretched-alike : (grow : Nat → Nat) (r : Nat) (s : C.Search A) (s′ : Keep.Search A) → s ≈ˢ s′ → stretched grow r s ≡ BA.stretched grow r s′
stretched-alike grow zero    s s′ e = refl
stretched-alike grow (suc r) s s′ e = price-alike (C.now′ s) (Keep.now′ s′) (Old.now≈ e) +≡ stretched-alike grow r _ _ (Old.tick-alike grow s s′ e)

stretched≤ : (grow : Nat → Nat) (r : Nat) (s : C.Search A) (s′ : Keep.Search A) → s ≈ˢ s′ → stretched grow r s ≤ (r + r) + length (C.later (C.now′ s))
stretched≤ grow r s s′ e = subst (stretched grow r s ≤_) (cong ((r + r) +_) (sym (Old.same-waiting (C.later (C.now′ s)) (Keep.later (Keep.now′ s′)) (Old.waiting∼ (Old.now≈ e)))))
  (subst (_≤ (r + r) + length (Keep.later (Keep.now′ s′))) (sym (stretched-alike grow r s s′ e)) (BA.stretched≤ grow r s′))

------------------------------------------------------------------------
-- A client that begins at a root

module _ {A : Set} (grow : Nat → Nat) (n g : Nat) (x : Tree A) (qs : List (Nat × Nat)) where

  private
    end  = snd (replies grow qs (opening-search n g x))
    old  = C.requests grow (convert grow qs (opening-search n g x)) (C.opening n g x)
    out  = D.given (chunks (fst (replies grow qs (opening-search n g x))))
    same = same-chunks grow qs (opening-search n g x)
    out≡ = cong D.given (fst same)
    listed = snd (D.requests grow (convert grow qs (opening-search n g x)) (D.opening n g [] x))

  -- At any pause, also inside a transfer: each derivation is behind one answer that was
  -- given or one part of what is left, and behind no other. `listed` is CA14G's state.
  accounted : {v : A} → (v ∈ out) ⊎ D.Behind (Keep.now′ listed) v ≅ Derivation [] x v
  accounted {v} = subst (λ vs → (v ∈ vs) ⊎ D.Behind (Keep.now′ listed) v ≅ Derivation [] x v) (sym out≡)
    (CC.accounted grow n g x (convert grow qs (opening-search n g x)))

  -- `exhausted` is true: with nothing held, the client has every answer once.
  complete : Empty (latest (now′ end)) → phase (now′ end) ≡ over exhausted → {v : A} → v ∈ out ≅ Derivation [] x v
  complete e p {v} = subst (λ vs → v ∈ vs ≅ Derivation [] x v) (sym out≡)
    (CC.complete grow n g x (convert grow qs (opening-search n g x))
      (subst (λ s → Empty (C.latest (C.now′ s))) (snd same) (subst Empty (held-closed end) e))
      (subst (λ s → Old.Done (C.now′ s)) (snd same) (at-end (now′ end) p)))
    where
    Over : Phase → Set
    Over (over exhausted) = ⊤
    Over _                = ⊥
    at-end : (σ : State A) → phase σ ≡ over exhausted → Old.Done (closed σ)
    at-end (searching _ [] [])      p = tt , tt
    at-end (searching _ [] (_ ∷ _)) p = ⊥-elim (subst Over (sym p) tt)
    at-end (searching _ (_ ∷ _) _)  p = ⊥-elim (subst Over (sym p) tt)
    at-end (opening _ _ _ _ _)      p = ⊥-elim (subst Over (sym p) tt)

ticks : (Nat → Nat) → Nat → Search A → Search A
ticks grow zero    s = s
ticks grow (suc q) s = ticks grow q (tick grow s)

ticks-alike : (grow : Nat → Nat) (q : Nat) (s : Search A) (r : B.Search A) → s ≋ˢ r → ticks grow q s ≋ˢ BA.ticks grow q r
ticks-alike grow zero    s r e = e
ticks-alike grow (suc q) s r e = ticks-alike grow q _ _ (tick-alike grow s r e)

-- For every price f, after at most this many microsteps all answers up to a limit m ≥ f are held.
in-reach : (grow : Nat → Nat) (x : Tree A) (n g f : Nat)
         → Σ Nat λ m → Σ Nat λ r → Σ Nat λ q → (f ≤ m) × ((r ≤ f) × ((q ≤ ((cost m [] x + r) + (cost m [] x + r)) + 0)
         × ({v : A} → v ∈ latest (now′ (ticks grow q (opening-search n g x))) ≅ v ∈ answers (search m [] x))))
in-reach {A} grow x n g f = m , r , q , fst (snd (snd (snd old))) , fst (snd (snd (snd (snd old)))) , fst (snd (snd (snd (snd (snd old))))) ,
  λ {v} → subst (λ vs → v ∈ vs ≅ v ∈ answers (search m [] x)) (sym same) (snd (snd (snd (snd (snd (snd (snd old)))))))
  where
  old = BA.in-reach grow [] x n g f
  m = fst old
  r = fst (snd old)
  q = fst (snd (snd old))
  here : Search A
  here = ticks grow q (opening-search n g x)
  there : B.Search A
  there = BA.ticks grow q (BA.opening-search n g [] x)
  held : (σ : B.State A) → B.latest σ ≡ Keep.latest (BS.closed σ)
  held (B.searching _ _ _)   = refl
  held (B.opening _ _ _ _ _) = refl
  same : latest (now′ here) ≡ Keep.latest (BS.closed (B.now′ there))
  same = trans (latest-alike (now′ here) (B.now′ there) (snd (ticks-alike grow q (opening-search n g x) (BA.opening-search n g [] x) (root-alike n g x)))) (held (B.now′ there))
