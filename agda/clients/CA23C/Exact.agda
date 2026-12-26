{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA23C, the notes of the next q transitions are exactly what a caller with q
-- transitions can learn who sees answers and statuses. Requests are answered from the
-- notes (`read-is`), also if each depends on what was seen, and if the caller is told what
-- each cost (`from-notes`). And the notes can be made from the replies to one fixed list
-- of requests (`noted-is`). So two sessions show the same exactly if their notes are the
-- same. They needn't be sessions of one search.
module CA23C.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; Dec; yes; no; Discrete)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto)
open import CA11F.Meaning using (onto-[])
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA14G.Demand using (Asked; asked; ask-is; used; within)
open import CA11J.Rounds
open import CA11J.RoundsCertified using (more-is)
open import CA13D.Arithmetic using (_-_)
open import CA19J.Runs
open import CA20J.Checkpoint using (to-the-last; probe; same-spent)
open import CA23C.Trace
open Keep using (Search; search′; state; tick; ask; still; advance; advanceC; opened)

private variable
  A : Set

------------------------------------------------------------------------
-- How often `ask` goes on, as a function of its own

private
  made-by : (k w : Nat) → Search A → Nat
  made-by zero    w       s                                       = zero
  made-by (suc k) zero    s                                       = zero
  made-by (suc k) (suc w) (search′ g (state vs [] []))            = zero
  made-by (suc k) (suc w) (search′ g (state vs [] ws@(_ ∷ _)))    = suc (made-by (suc k) w (search′ g (state vs (opened g ws []) [])))
  made-by (suc k) (suc w) (search′ g (state vs (item n δ t ∷ p) ws)) = suc (made-by (still t k) w (search′ g (advance vs ws n δ t p)))

  made-is : (k w : Nat) (s : Search A) → used (ask-is by-one k w s) ≡ made-by k w s
  made-is zero    w       s                                       = refl
  made-is (suc k) zero    s                                       = refl
  made-is (suc k) (suc w) (search′ g (state vs [] []))            = refl
  made-is (suc k) (suc w) (search′ g (state vs [] ws@(_ ∷ _)))
    with ask-is by-one (suc k) w (search′ (by-one g) (state vs (opened g ws []) [])) | made-is (suc k) w (search′ g (state vs (opened g ws []) []))
  ... | asked u l a (inl f) | e = cong suc e
  ... | asked u l a (inr f) | e = cong suc e
  made-is (suc k) (suc w) (search′ g (state vs (item n δ t ∷ p) ws))
    with ask-is by-one (still t k) w (search′ g (advance vs ws n δ t p)) | made-is (still t k) w (search′ g (advance vs ws n δ t p))
  ... | asked u l a (inl f) | e = cong suc e
  ... | asked u l a (inr f) | e = cong suc e

  -- Neither depends on the answers that are held.
  tick-is : (g : Nat) (vs : List A) (n : Nat) (δ : Decisions) (t : Tree A) (p : List (Item A)) (ws : List (Waiting A)) (us : List A)
          → search′ g (advance (vs ++ us) ws n δ t p) ≡ hold us (search′ g (advance vs ws n δ t p))
  tick-is g vs n δ t p ws us = tick-hold us (search′ g (state vs (item n δ t ∷ p) ws))

  ask-hold : (k w : Nat) (us : List A) (s : Search A) → ask by-one k w (hold us s) ≡ hold us (ask by-one k w s)
  ask-hold zero    w       us s                                            = refl
  ask-hold (suc k) zero    us s                                            = refl
  ask-hold (suc k) (suc w) us (search′ g (state vs [] []))                 = refl
  ask-hold (suc k) (suc w) us (search′ g (state vs [] ws@(_ ∷ _)))         = ask-hold (suc k) w us (search′ g (state vs (opened g ws []) []))
  ask-hold (suc k) (suc w) us (search′ g (state vs (item n δ t ∷ p) ws))   =
    trans (cong (ask by-one (still t k) w) (tick-is g vs n δ t p ws us)) (ask-hold (still t k) w us (search′ g (advance vs ws n δ t p)))

  made-hold : (k w : Nat) (us : List A) (s : Search A) → made-by k w (hold us s) ≡ made-by k w s
  made-hold zero    w       us s                                          = refl
  made-hold (suc k) zero    us s                                          = refl
  made-hold (suc k) (suc w) us (search′ g (state vs [] []))               = refl
  made-hold (suc k) (suc w) us (search′ g (state vs [] ws@(_ ∷ _)))       = cong suc (made-hold (suc k) w us (search′ g (state vs (opened g ws []) [])))
  made-hold (suc k) (suc w) us (search′ g (state vs (item n δ t ∷ p) ws)) =
    cong suc (trans (cong (made-by (still t k) w) (tick-is g vs n δ t p ws us)) (made-hold (still t k) w us (search′ g (advance vs ws n δ t p))))

  onto-++ : (vs us ys : List A) → onto (vs ++ us) ys ≡ onto us (onto vs ys)
  onto-++ []       us ys = refl
  onto-++ (v ∷ vs) us ys = onto-++ vs us (v ∷ ys)

  -- An answer that was held comes first.
  first-held : (v : A) (s : Search A) → paused (hold (v ∷ []) s) ≡ ((v ∷ fst (paused s)) , snd (paused s))
  first-held v (search′ g (state vs ps ws)) = cong (_, session ps ws) (onto-++ vs (v ∷ []) [])

------------------------------------------------------------------------
-- One transition

private
  -- What it does to a session: there is none, or it is silent, or it gives an answer.
  data Next {A : Set} (x : Session A) : Set where
    over  : state-of x ≡ exhausted
          → ((k w : Nat) → (more (k answers-within w) x ≡ ([] , x)) × (used-by (k answers-within w) x ≡ zero)) → Next x
    quiet : (y : Session A) → state-of x ≡ cut → stepped 1 x ≡ ([] , y)
          → ((k w : Nat) → (more (suc k answers-within suc w) x ≡ more (suc k answers-within w) y) × (used-by (suc k answers-within suc w) x ≡ suc (used-by (suc k answers-within w) y))) → Next x
    gave  : (v : A) (y : Session A) → state-of x ≡ cut → stepped 1 x ≡ ((v ∷ []) , y)
          → ((k w : Nat) → (more (suc k answers-within suc w) x ≡ ((v ∷ fst (more (k answers-within w) y)) , snd (more (k answers-within w) y)))
                         × (used-by (suc k answers-within suc w) x ≡ suc (used-by (k answers-within w) y))) → Next x

  via : (k w k′ w′ : Nat) (x y : Session A) (m : Nat) → ask by-one k w (resumed x) ≡ ask by-one k′ w′ (resumed y) → made-by k w (resumed x) ≡ suc (made-by k′ w′ (resumed y))
      → (more (k answers-within w) x ≡ more (k′ answers-within w′) y) × (used-by (k answers-within w) x ≡ suc (used-by (k′ answers-within w′) y))
  via k w k′ w′ x y m e f = trans (more-is k w x) (trans (cong paused e) (sym (more-is k′ w′ y))) ,
    trans (made-is k w (resumed x)) (trans f (cong suc (sym (made-is k′ w′ (resumed y)))))

  next : (x : Session A) → Next x
  next (session [] []) = over refl λ k w → trans (more-is k w (session [] [])) (cong paused (stays k w)) , trans (made-is k w (resumed (session [] []))) (none k w)
    where
    stays : (k w : Nat) → ask by-one k w (resumed (session [] [])) ≡ resumed (session [] [])
    stays zero    w       = refl
    stays (suc k) zero    = refl
    stays (suc k) (suc w) = refl
    none : (k w : Nat) → made-by k w (resumed (session [] [])) ≡ zero
    none zero    w       = refl
    none (suc k) zero    = refl
    none (suc k) (suc w) = refl
  next x@(session [] ws@(_ ∷ _)) = quiet y refl refl λ k w → via (suc k) (suc w) (suc k) w x y 0 refl refl
    where y = session (opened 0 ws []) []
  next x@(session (item n δ (ret v) ∷ p) ws) = gave v y refl refl λ k w →
    trans (more-is (suc k) (suc w) x) (trans (cong paused (ask-hold k w (v ∷ []) (resumed y))) (trans (first-held v (ask by-one k w (resumed y))) (cong (λ r → (v ∷ fst r) , snd r) (sym (more-is k w y))))) ,
    trans (made-is (suc k) (suc w) (resumed x)) (cong suc (trans (made-hold k w (v ∷ []) (resumed y)) (sym (made-is k w (resumed y)))))
    where y = session p ws
  next x@(session (item n δ fail ∷ p) ws) = quiet y refl refl λ k w → via (suc k) (suc w) (suc k) w x y 0 refl refl
    where y = session p ws
  next x@(session (item n δ (choice i l r) ∷ p) ws) = by (decided i δ) n refl refl
    where
    by : (d : Maybe Bool) (m : Nat) → decided i δ ≡ d → n ≡ m → Next x
    by (just false) m       e refl = quiet y refl (cong (λ d → paused (search′ 0 (advanceC d [] ws n δ i l r p))) e) λ k w → via (suc k) (suc w) (suc k) w x y 0
        (cong (λ d → ask by-one (suc k) w (search′ 0 (advanceC d [] ws n δ i l r p))) e) (cong (λ d → suc (made-by (suc k) w (search′ 0 (advanceC d [] ws n δ i l r p)))) e)
      where y = session (item n δ l ∷ p) ws
    by (just true)  m       e refl = quiet y refl (cong (λ d → paused (search′ 0 (advanceC d [] ws n δ i l r p))) e) λ k w → via (suc k) (suc w) (suc k) w x y 0
        (cong (λ d → ask by-one (suc k) w (search′ 0 (advanceC d [] ws n δ i l r p))) e) (cong (λ d → suc (made-by (suc k) w (search′ 0 (advanceC d [] ws n δ i l r p)))) e)
      where y = session (item n δ r ∷ p) ws
    by nothing      zero    e refl = quiet y refl (cong (λ d → paused (search′ 0 (advanceC d [] ws 0 δ i l r p))) e) λ k w → via (suc k) (suc w) (suc k) w x y 0
        (cong (λ d → ask by-one (suc k) w (search′ 0 (advanceC d [] ws 0 δ i l r p))) e) (cong (λ d → suc (made-by (suc k) w (search′ 0 (advanceC d [] ws 0 δ i l r p)))) e)
      where y = session p (waits δ i l r ∷ ws)
    by nothing      (suc m) e refl = quiet y refl (cong (λ d → paused (search′ 0 (advanceC d [] ws (suc m) δ i l r p))) e) λ k w → via (suc k) (suc w) (suc k) w x y 0
        (cong (λ d → ask by-one (suc k) w (search′ 0 (advanceC d [] ws (suc m) δ i l r p))) e) (cong (λ d → suc (made-by (suc k) w (search′ 0 (advanceC d [] ws (suc m) δ i l r p)))) e)
      where y = session (item m ((i , false) ∷ δ) l ∷ item m ((i , true) ∷ δ) r ∷ p) ws

  told-cut : (q : Nat) (x : Session A) {vs : List A} {y : Session A} → state-of x ≡ cut → stepped 1 x ≡ (vs , y) → trace (suc q) x ≡ add vs (trace q y)
  told-cut q x c e = trans (cong (λ st → told st (suc q) x) c) (cong (λ r → add (fst r) (trace q (snd r))) e)

  told-over : (q : Nat) (x : Session A) → state-of x ≡ exhausted → trace q x ≡ ended
  told-over q x c = cong (λ st → told st q x) c

-- The notes begin with the status.
shows-is : (q : Nat) (x : Session A) → shows (trace q x) ≡ state-of x
shows-is q x = by (next x) q
  where
  by : Next x → (q : Nat) → shows (trace q x) ≡ state-of x
  by (over c _)      q       = trans (cong shows (told-over q x c)) (sym c)
  by (quiet y c e _) zero    = trans (cong (λ st → shows (told st 0 x)) c) (sym c)
  by (quiet y c e _) (suc q) = trans (cong shows (told-cut q x c e)) (sym c)
  by (gave v y c e _) zero    = trans (cong (λ st → shows (told st 0 x)) c) (sym c)
  by (gave v y c e _) (suc q) = trans (cong shows (told-cut q x c e)) (sym c)

-- No transition gives more than one answer.
one-step : (x : Session A) → (fst (stepped 1 x) ≡ []) ⊎ (Σ A λ v → fst (stepped 1 x) ≡ v ∷ [])
one-step x = by (next x)
  where
  by : Next x → (fst (stepped 1 x) ≡ []) ⊎ (Σ _ λ v → fst (stepped 1 x) ≡ v ∷ [])
  by (over c h)       = inl (cong fst (trans (sym (to-the-last 1 1 x tt)) (fst (h 1 1))))
  by (quiet y c e _)  = inl (cong fst e)
  by (gave v y c e _) = inr (v , cong fst e)

------------------------------------------------------------------------
-- A request is answered from the notes

private
  none-made : (k : Nat) (x : Session A) → (more (k answers-within 0) x ≡ ([] , x)) × (used-by (k answers-within 0) x ≡ zero)
  none-made k x@(session ps ws) = trans (more-is k 0 x) (cong paused (same k)) , trans (made-is k 0 (resumed x)) (none k)
    where
    same : (k : Nat) → ask by-one k 0 (resumed x) ≡ resumed x
    same zero    = refl
    same (suc k) = refl
    none : (k : Nat) → made-by k 0 (resumed x) ≡ zero
    none zero    = refl
    none (suc k) = refl

  none-wanted : (w : Nat) (x : Session A) → (more (0 answers-within w) x ≡ ([] , x)) × (used-by (0 answers-within w) x ≡ zero)
  none-wanted w x@(session ps ws) = more-is 0 w x , refl

  as-read : (n : Nat) → List A × Session A → Nat → Read A
  as-read n (vs , y) m = reading vs m (trace (n - m) y)

  same-read : (n : Nat) {r r′ : List A × Session A} {m m′ : Nat} → r ≡ r′ → m ≡ m′ → as-read n r m ≡ as-read n r′ m′
  same-read n refl refl = refl

read-is : (k w n : Nat) (x : Session A) → w ≤ n → read k w (trace n x) ≡ as-read n (more (k answers-within w) x) (used-by (k answers-within w) x)
read-is zero    w       n       x p = sym (same-read n (fst (none-wanted w x)) (snd (none-wanted w x)))
read-is (suc k) zero    n       x p = sym (same-read n (fst (none-made (suc k) x)) (snd (none-made (suc k) x)))
read-is (suc k) (suc w) (suc n) x p = by (next x)
  where
  r = suc k answers-within suc w
  by : Next x → read (suc k) (suc w) (trace (suc n) x) ≡ as-read (suc n) (more r x) (used-by r x)
  by (over c h) = trans (cong (read (suc k) (suc w)) (told-over (suc n) x c))
    (sym (trans (same-read (suc n) (fst (h (suc k) (suc w))) (snd (h (suc k) (suc w)))) (cong (reading [] 0) (told-over (suc n) x c))))
  by (quiet y c e h) = trans (cong (read (suc k) (suc w)) (told-cut n x c e)) (trans (cong one-more (read-is (suc k) w n y p))
    (sym (same-read (suc n) (fst (h k w)) (snd (h k w)))))
  by (gave v y c e h) = trans (cong (read (suc k) (suc w)) (told-cut n x c e)) (trans (cong (with-answer v) (read-is k w n y p))
    (sym (same-read (suc n) (fst (h k w)) (snd (h k w)))))

------------------------------------------------------------------------
-- So everything that a caller sees is

private
  minus-is : (a b : Nat) → (a + b) - a ≡ b
  minus-is zero    b = refl
  minus-is (suc a) b = minus-is a b

  least-right : (a b : Nat) → least a b ≤ b
  least-right zero    b       = tt
  least-right (suc a) zero    = tt
  least-right (suc a) (suc b) = least-right a b

  larger : (a b : Nat) → a ≤ a + b
  larger a b = subst (_≤ a + b) (+-zero a) (≤-both a a 0 b (≤-refl a) tt)

  assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  assoc zero    b c = refl
  assoc (suc a) b c = cong suc (assoc a b c)

  -- What is left when u are gone covers what is left of a smaller number when p ≥ u are.
  less-gone : (b n u p : Nat) → u ≤ p → p ≤ b → b ≤ n → b - p ≤ n - u
  less-gone b       n       zero    p       l m k = ≤-trans (b - p) b n (smaller b p) k
    where
    smaller : (b p : Nat) → b - p ≤ b
    smaller b       zero    = ≤-refl b
    smaller zero    (suc p) = tt
    smaller (suc b) (suc p) = ≤-suc (b - p) b (smaller b p)
  less-gone (suc b) (suc n) (suc u) (suc p) l m k = less-gone b n u p l m k

from-notes : (c : Charge) → Fair c → (b n : Nat) (P : Plan A) (x : Session A) → b ≤ n → watched c b P x ≡ watched-from c b P (trace n x)
from-notes c fair b n stop                             x p = refl
from-notes {A = A} c fair b n (asks (k answers-within w) next) x p = sym (trans (cong go (read-is k v n x (≤-trans v b n (least-right w b) p))) (one (shows-is (n - u) y)))
  where
  v = least w b
  r = k answers-within v
  y = snd (more r x)
  u = used-by r x
  made-few : u ≤ v
  made-few = within (ask-is by-one k v (resumed x))
  go : Read A → List (Reply A)
  go (reading vs m t) = reply vs (shows t) m ∷ watched-from c (b - c v m) (next (reply vs (shows t) m)) t
  one : shows (trace (n - u) y) ≡ state-of y → go (as-read n (more r x) u) ≡ reply (fst (more r x)) (state-of y) u ∷ watched c (b - c v u) (next (reply (fst (more r x)) (state-of y) u)) y
  one e = trans (cong (λ st → reply (fst (more r x)) st u ∷ watched-from c (b - c v u) (next (reply (fst (more r x)) st u)) (trace (n - u) y)) e)
    (cong (reply (fst (more r x)) (state-of y) u ∷_) (sym (from-notes c fair (b - c v u) (n - u) (next (reply (fst (more r x)) (state-of y) u)) y
      (less-gone b n u (c v u) (fst (fair v u made-few)) (≤-trans (c v u) v b (snd (fair v u made-few)) (least-right w b)) p))))

-- For a list with quotas of at most n together, no budget is needed.
replies-are : (n : Nat) (rs : List Request) (x : Session A) → quotas rs ≤ n → replies rs x ≡ replies-from rs (trace n x)
replies-are n []                          x p = refl
replies-are {A = A} n ((k answers-within w) ∷ rs) x p = sym (trans (cong go (read-is k w n x (≤-trans w (w + quotas rs) n (larger w (quotas rs)) p)))
    (trans (cong (λ st → (fst (more r x) , st) ∷ replies-from rs (trace (n - u) y)) (shows-is (n - u) y)) (cong ((fst (more r x) , state-of y) ∷_) (sym (replies-are (n - u) rs y rest-fits)))))
  where
  r = k answers-within w
  y = snd (more r x)
  u = used-by r x
  go : Read A → List (Shown A)
  go (reading vs _ t) = (vs , shows t) ∷ replies-from rs t
  rest-fits : quotas rs ≤ n - u
  rest-fits = subst (_≤ n - u) (minus-is w (quotas rs)) (less-gone (w + quotas rs) n u w (within (ask-is by-one k w (resumed x))) (larger w (quotas rs)) p)

------------------------------------------------------------------------
-- And one list of requests shows all of the notes

private
  noted-ones : (q : Nat) (x : Session A) → noted-now (state-of x) (replies (ones q) x) ≡ trace q x
  noted-ones q x = by (state-of x) q refl
    where
    by : (st : Status) (q : Nat) → state-of x ≡ st → noted-now st (replies (ones q) x) ≡ told st q x
    by exhausted q       c = refl
    by cut       zero    c = refl
    by cut       (suc q) c = trans (cong on (to-the-last 1 1 x tt)) (cong (add (fst (stepped 1 x))) (noted-ones q (snd (stepped 1 x))))
      where
      on : List _ × Session _ → Trace _
      on (vs , y) = add vs (noted-now (state-of y) (replies (ones q) y))

noted-is : (q : Nat) (x : Session A) → noted (replies (steps q) x) ≡ trace q x
noted-is q x = trans (cong (λ y → noted-now (state-of y) (replies (ones q) y)) (cong snd (fst (none-made 0 x)))) (noted-ones q x)

steps-cost : (q : Nat) → quotas (steps q) ≡ q
steps-cost zero    = refl
steps-cost (suc q) = cong suc (steps-cost q)

------------------------------------------------------------------------
-- The criterion, for any two sessions with answers of one type

module _ (q : Nat) (x y : Session A) where

  -- The same notes: no caller sees a difference, whatever is paid and told.
  alike : trace q x ≡ trace q y → (c : Charge) → Fair c → (P : Plan A) → watched c q P x ≡ watched c q P y
  alike e c fair P = trans (from-notes c fair q q P x (≤-refl q)) (trans (cong (watched-from c q P) e) (sym (from-notes c fair q q P y (≤-refl q))))

  alike-lists : trace q x ≡ trace q y → (rs : List Request) → quotas rs ≤ q → replies rs x ≡ replies rs y
  alike-lists e rs p = trans (replies-are q rs x p) (trans (cong (replies-from rs) e) (sym (replies-are q rs y p)))

  -- The same replies to one list, whose quotas are q together: the same notes.
  told-apart : replies (steps q) x ≡ replies (steps q) y → trace q x ≡ trace q y
  told-apart e = trans (sym (noted-is q x)) (trans (cong noted e) (noted-is q y))

------------------------------------------------------------------------
-- The first disagreement, if answers can be compared

private
  added : (i : Nat) (vs : List A) (t : Trace A) → up-to (suc i) (add vs t) ≡ add vs (up-to i t)
  added i []       t = refl
  added i (v ∷ vs) t = refl

  stops : (vs : List A) (t : Trace A) → up-to 0 (add vs t) ≡ going
  stops []       t = refl
  stops (v ∷ vs) t = refl

  ends : (i : Nat) → up-to i (ended {A}) ≡ ended
  ends zero    = refl
  ends (suc i) = refl

up-to-is : (i q : Nat) (x : Session A) → i ≤ q → up-to i (trace q x) ≡ trace i x
up-to-is i q x p = by (state-of x) refl i q p
  where
  one = stepped 1 x
  by : (st : Status) → state-of x ≡ st → (i q : Nat) → i ≤ q → up-to i (trace q x) ≡ trace i x
  by exhausted c i       q       p = trans (cong (up-to i) (told-over q x c)) (trans (ends i) (sym (told-over i x c)))
  by cut       c zero    zero    p = trans (cong (λ st → up-to 0 (told st 0 x)) c) (sym (cong (λ st → told st 0 x) c))
  by cut       c zero    (suc q) p = trans (cong (up-to 0) (told-cut q x c refl)) (trans (stops (fst one) (trace q (snd one))) (sym (cong (λ st → told st 0 x) c)))
  by cut       c (suc i) (suc q) p = trans (cong (up-to (suc i)) (told-cut q x c refl)) (trans (added i (fst one) (trace q (snd one)))
    (trans (cong (add (fst one)) (up-to-is i q (snd one) p)) (sym (told-cut i x c refl))))

private
  apart-by : {B : Set} (f : Trace A → B) {t u : Trace A} → (f t ≡ f u → ⊥) → t ≡ u → ⊥
  apart-by f n e = n (cong f e)

  kind : Trace A → Nat
  kind ended        = 0
  kind going        = 1
  kind (silent _)   = 2
  kind (yields _ _) = 3

  later : Trace A → Trace A
  later (silent t)   = t
  later (yields v t) = t
  later t            = t

  answer : Trace A → Maybe A
  answer (yields v t) = just v
  answer _            = nothing

compared : Discrete A → Discrete (Trace A)
compared d ended        ended        = yes refl
compared d ended        going        = no (apart-by kind λ ())
compared d ended        (silent _)   = no (apart-by kind λ ())
compared d ended        (yields _ _) = no (apart-by kind λ ())
compared d going        ended        = no (apart-by kind λ ())
compared d going        going        = yes refl
compared d going        (silent _)   = no (apart-by kind λ ())
compared d going        (yields _ _) = no (apart-by kind λ ())
compared d (silent _)   ended        = no (apart-by kind λ ())
compared d (silent _)   going        = no (apart-by kind λ ())
compared d (silent t)   (silent u)   = by (compared d t u)
  where
  by : Dec (t ≡ u) → Dec (silent t ≡ silent u)
  by (yes e) = yes (cong silent e)
  by (no n)  = no (apart-by later n)
compared d (silent _)   (yields _ _) = no (apart-by kind λ ())
compared d (yields _ _) ended        = no (apart-by kind λ ())
compared d (yields _ _) going        = no (apart-by kind λ ())
compared d (yields _ _) (silent _)   = no (apart-by kind λ ())
compared d (yields v t) (yields w u) = by (d v w) (compared d t u)
  where
  by : Dec (v ≡ w) → Dec (t ≡ u) → Dec (yields v t ≡ yields w u)
  by (yes refl) (yes e) = yes (cong (yields v) e)
  by (yes _)    (no n)  = no (apart-by later n)
  by (no n)     _       = no (apart-by answer (λ e → n (cong (λ { (just a) → a ; nothing → v }) e)))

-- No difference within q, or the least budget that shows one, with requests that do.
First-difference : (q : Nat) (x y : Session A) → Set
First-difference q x y = Σ Nat λ j → (j ≤ q) × ((replies (steps j) x ≡ replies (steps j) y → ⊥)
  × ((i : Nat) → suc i ≤ j → (rs : List Request) → quotas rs ≤ i → replies rs x ≡ replies rs y))

search-difference : Discrete A → (q : Nat) (x y : Session A) → (trace q x ≡ trace q y) ⊎ First-difference q x y
search-difference d zero x y = by (compared d (trace 0 x) (trace 0 y))
  where
  by : Dec (trace 0 x ≡ trace 0 y) → (trace 0 x ≡ trace 0 y) ⊎ First-difference 0 x y
  by (yes e) = inl e
  by (no n)  = inr (0 , (tt , ((λ e → n (told-apart 0 x y e)) , λ i ())))
search-difference d (suc q) x y = by (search-difference d q x y) (compared d (trace (suc q) x) (trace (suc q) y))
  where
  by : (trace q x ≡ trace q y) ⊎ First-difference q x y → Dec (trace (suc q) x ≡ trace (suc q) y) → (trace (suc q) x ≡ trace (suc q) y) ⊎ First-difference (suc q) x y
  by (inr (j , (l , h))) _       = inr (j , (≤-suc j q l , h))
  by (inl _)             (yes e) = inl e
  by (inl e)             (no n)  = inr (suc q , (≤-refl q , ((λ e → n (told-apart (suc q) x y e)) ,
    λ i l → alike-lists i x y (trans (sym (up-to-is i q x l)) (trans (cong (up-to i) e) (up-to-is i q y l))))))

------------------------------------------------------------------------
-- Without a limit, within one search: CA20J's number

module _ (first : Nat) (t : Tree A) where

  private
    x₀ = by-rounds first t

  same-number : (rs rs′ : List Request) → ((q : Nat) → trace q (snd (serve rs x₀)) ≡ trace q (snd (serve rs′ x₀))) → spent rs x₀ ≡ spent rs′ x₀
  same-number rs rs′ e = same-spent first t rs rs′ λ q → trans (seen q (snd (serve rs x₀))) (trans (cong (λ t → shows (rest (read q q t))) (e q)) (sym (seen q (snd (serve rs′ x₀)))))
    where
    seen : (q : Nat) (x : Session A) → state-of (snd (serve (probe q) x)) ≡ shows (rest (read q q (trace q x)))
    seen q x = sym (trans (cong (λ r → shows (rest r)) (read-is q q q x (≤-refl q))) (shows-is (q - used-by (q answers-within q) x) (snd (more (q answers-within q) x))))
