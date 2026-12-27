{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27J, the other direction. A search from its beginning holds one subtree, and one
-- that waits for the next round counts as two. So its whole word is `Whole`, whatever the
-- tree and the first limit are. With CA27J.Fresh these are just the words of such searches.
--
-- What the other modules use of this is `begins`: after one transition the search is over,
-- or it isn't over after two either.
module CA27J.Held where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item)
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; SessionIn; by-rounds-in)
open import CA11J.RoundsStoresCertified using (opened-alike-in)
open import CA14G.Machine using (Waiting; waits; module Keep)
open import CA19J.Runs using (stepped; ≤-trans)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; trace; shows)
open import CA24C.Exact using (notes-alike)
open import CA24C.Observed using (notes)
open import CA25K.Probing using (length)
open import CA27J.Words

private variable
  A : Set

held : Session A → Nat
held (session is ws) = length is + (length ws + length ws)

private
  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  +0 : (m : Nat) → m + 0 ≡ m
  +0 zero    = refl
  +0 (suc m) = cong suc (+0 m)

  up : (a : Nat) → a ≤ suc a
  up a = ≤-suc a a (≤-refl a)

  up2 : (a : Nat) → a ≤ suc (suc a)
  up2 a = ≤-suc a (suc a) (up a)

  -- A new round has two items for each subtree that waited.
  opened-many : (g : Nat) (ws : List (Waiting A)) (is : List (Item A)) → length (Keep.opened g ws is) ≡ (length ws + length ws) + length is
  opened-many g []                   is = refl
  opened-many g (waits δ i l r ∷ ws) is =
    trans (opened-many g ws _) (trans (+-suc (n + n) (suc (length is))) (cong suc (trans (+-suc (n + n) (length is)) (cong (_+ length is) (sym (+-suc n n))))))
    where n = length ws

  -- What a transition does to the number that is held.
  Change : Maybe A → Nat → Nat → Set
  Change nothing  before after = (after ≤ suc before) × (before ≤ suc after)
  Change (just _) before after = before ≡ suc after

  data Step (x : Session A) : Set where
    over  : held x ≡ 0 → Step x
    moves : (l : Maybe A) (y : Session A) → 1 ≤ held x → Change l (held x) (held y) → trace 0 x ≡ going → ((q : Nat) → trace (suc q) x ≡ note l (trace q y)) → Step x

  step : (x : Session A) → Step x
  step (session [] []) = over refl
  step (session [] ws@(_ ∷ _)) = moves nothing (session (Keep.opened 0 ws []) []) tt
    (subst (_≤ suc m) (sym same) (up m) , subst (λ n → m ≤ suc n) (sym same) (up m)) refl (λ q → refl)
    where
    m = held (session [] ws)
    same : held (session (Keep.opened 0 ws []) []) ≡ m
    same = trans (+0 _) (trans (opened-many 0 ws []) (+0 _))
  step (session (item n δ (ret v) ∷ is) ws) = moves (just v) (session is ws) tt refl refl (λ q → refl)
  step (session (item n δ fail ∷ is) ws)    = moves nothing (session is ws) tt (up2 (held (session is ws)) , ≤-refl (held (session is ws))) refl (λ q → refl)
  step {A = A} (session (item n δ (choice i l r) ∷ is) ws) = by (decided i δ) n refl refl
    where
    x = session (item n δ (choice i l r) ∷ is) ws
    m = held (session is ws)
    after : Maybe Bool → List A × Session A
    after d = paused (Keep.search′ 0 (Keep.advanceC d [] ws n δ i l r is))
    to : (d : Maybe Bool) → decided i δ ≡ d → fst (after d) ≡ [] → Change {A = A} nothing (suc m) (held (snd (after d))) → Step x
    to d e none c = moves nothing (snd (after d)) tt c refl
      λ q → trans (cong (λ d → add (fst (after d)) (trace q (snd (after d)))) e) (cong (λ vs → add vs (trace q (snd (after d)))) none)
    two : (k : Nat) → k ≡ suc (suc m) → (k ≤ suc (suc m)) × (suc m ≤ suc k)
    two .(suc (suc m)) refl = ≤-refl (suc (suc m)) , up2 (suc m)
    by : (d : Maybe Bool) (k : Nat) → decided i δ ≡ d → n ≡ k → Step x
    by (just false) k       e _    = to (just false) e refl (up (suc m) , up (suc m))
    by (just true)  k       e _    = to (just true) e refl (up (suc m) , up (suc m))
    by nothing      zero    e refl = to nothing e refl (two _ (trans (cong (length is +_) (cong suc (+-suc (length ws) (length ws)))) (trans (+-suc (length is) _) (cong suc (+-suc (length is) _)))))
    by nothing      (suc k) e refl = to nothing e refl (two _ refl)

  -- The notes of a word that is over at once.
  not-empty : (q : Nat) (l : Maybe A) (w : Word A) → trace q (session [] []) ≡ as-notes (l ∷ w) → ⊥
  not-empty q nothing  w ()
  not-empty q (just _) w ()

  nothing-held : (x : Session A) → held x ≡ 0 → x ≡ session [] []
  nothing-held (session [] [])      e = refl
  nothing-held (session [] (_ ∷ _)) ()
  nothing-held (session (_ ∷ _) _)  ()

  behind : Trace A → Trace A
  behind (silent t)   = t
  behind (yields _ t) = t
  behind t            = t

  same-letter : (l k : Maybe A) {t u : Trace A} → note l t ≡ note k u → (l ≡ k) × (t ≡ u)
  same-letter nothing  nothing  e = refl , cong behind e
  same-letter (just v) (just w) e = cong first e , cong behind e
    where
    first : Trace _ → Maybe _
    first (yields u _) = just u
    first _            = just v
  same-letter nothing  (just _) ()
  same-letter (just _) nothing  ()

-- A session that holds at most c shows a word that c subtrees allow.
allowed : (w : Word A) (q c : Nat) (x : Session A) → held x ≤ c → trace q x ≡ as-notes w → Fine c w
allowed []      q c x h e = tt
allowed (l ∷ w) q c x h e with step x
... | over z = ⊥-elim (not-empty q l w (trans (cong (trace q) (sym (nothing-held x z))) e))
allowed (nothing ∷ w) zero    c x h e | moves k y one ch g t = ⊥-elim (no (trans (sym g) e))
  where
  no : {t : Trace _} → going ≡ silent t → ⊥
  no ()
allowed (just v ∷ w) zero    c x h e | moves k y one ch g t = ⊥-elim (no (trans (sym g) e))
  where
  no : {t : Trace _} → going ≡ yields v t → ⊥
  no ()
allowed (l ∷ w) (suc q) c x h e | moves k y one ch g t with same-letter k l (trans (sym (t q)) e)
allowed (nothing ∷ w) (suc q) zero    x h e | moves _ y one ch g t | refl , r = ⊥-elim (≤-trans 1 (held x) 0 one h)
allowed (nothing ∷ w) (suc q) (suc c) x h e | moves _ y one ch g t | refl , r = allowed w q (suc (suc c)) y (≤-trans (held y) (suc (held x)) (suc (suc c)) (fst ch) h) r
allowed (just v ∷ w)  (suc q) zero    x h e | moves _ y one ch g t | refl , r = ⊥-elim (≤-trans 1 (held x) 0 one h)
allowed (just v ∷ w)  (suc q) (suc c) x h e | moves _ y one ch g t | refl , r = allowed w q c y (subst (_≤ suc c) ch h) r

------------------------------------------------------------------------
-- How a search begins

data Begins (n : Nat → Trace A) : Set where
  leaf : (l : Maybe A) → ((q : Nat) → n (suc q) ≡ note l ended) → Begins n
  goes : (y : Session A) → held y ≡ 2 → ((q : Nat) → n (suc q) ≡ silent (trace q y)) → Begins n

begins : (h : Keeping) (first : Nat) (t : Tree A) → Begins (λ q → notes h q (by-rounds-in h first t))
begins {A = A} h first t = by t first
  where
  here : (first : Nat) (t : Tree A) (q : Nat) → notes h q (by-rounds-in h first t) ≡ trace q (by-rounds first t)
  here first t q = notes-alike h q _ _ (opened-alike-in h first t)
  by : (t : Tree A) (first : Nat) → Begins (λ q → notes h q (by-rounds-in h first t))
  by (ret v)        first       = leaf (just v) λ q → here first (ret v) (suc q)
  by fail           first       = leaf nothing λ q → here first fail (suc q)
  by (choice i l r) zero        = goes (session [] (waits [] i l r ∷ [])) refl λ q → here zero (choice i l r) (suc q)
  by (choice i l r) (suc first) = goes (session (item first ((i , false) ∷ []) l ∷ item first ((i , true) ∷ []) r ∷ []) []) refl λ q → here (suc first) (choice i l r) (suc q)

starts-going : (h : Keeping) (first : Nat) (t : Tree A) → notes h 0 (by-rounds-in h first t) ≡ going
starts-going h first t = trans (notes-alike h 0 _ _ (opened-alike-in h first t)) refl

-- While something is held the search isn't over.
alive-shows : (z : Session A) (q : Nat) → 1 ≤ held z → shows (trace q z) ≡ cut
alive-shows z q one with step z
... | over o = ⊥-elim (subst (1 ≤_) o one)
alive-shows z zero    one | moves l _ _ _ g _ = cong shows g
alive-shows z (suc q) one | moves l y _ _ _ t = trans (cong shows (t q)) (by l)
  where
  by : (l : Maybe _) → shows (note l (trace q y)) ≡ cut
  by nothing  = refl
  by (just _) = refl

-- Two subtrees outlast a transition.
two-last : (y : Session A) → held y ≡ 2 → (q : Nat) → Σ (Maybe A) λ l → Σ (Session A) λ z → (1 ≤ held z) × (trace (suc q) y ≡ note l (trace q z))
two-last y e q with step y
... | over z = ⊥-elim (no (trans (sym z) e))
  where
  no : 0 ≡ 2 → ⊥
  no ()
... | moves (just v) z one ch g t = just v , (z , (subst (1 ≤_) (one-less (trans (sym e) ch)) tt , t q))
  where
  one-less : {n : Nat} → 2 ≡ suc n → 1 ≡ n
  one-less e = cong (λ { zero → zero ; (suc n) → n }) e
... | moves nothing z one (_ , ch) g t = nothing , (z , (subst (_≤ suc (held z)) e ch , t q))

-- So the whole word of a search from its beginning is `Whole`.
whole : (h : Keeping) (first : Nat) (t : Tree A) (q : Nat) (w : Word A) → notes h q (by-rounds-in h first t) ≡ as-notes w → Whole w
whole {A = A} h first t q w e = by q w (begins h first t) e
  where
  n : Nat → Trace A
  n q = notes h q (by-rounds-in h first t)
  at-0 : n 0 ≡ going
  at-0 = starts-going h first t
  no-0 : (w : Word A) → going ≡ as-notes w → ⊥
  no-0 []            ()
  no-0 (nothing ∷ w) ()
  no-0 (just _ ∷ w)  ()
  no-end : {l : Maybe A} {t : Trace A} → note l t ≡ ended → ⊥
  no-end {nothing} ()
  no-end {just _}  ()
  alive : (z : Session A) (q : Nat) → 1 ≤ held z → trace q z ≡ ended → ⊥
  alive z q one e = no (trans (cong shows (sym e)) (alive-shows z q one))
    where
    no : exhausted ≡ cut → ⊥
    no ()
  by : (q : Nat) (w : Word A) → Begins n → n q ≡ as-notes w → Whole w
  by zero    w                         b            e = ⊥-elim (no-0 w (trans (sym at-0) e))
  by (suc q) []                        (leaf l t)   e = no-end {l} (trans (sym (t q)) e)
  by (suc q) []                        (goes y _ t) e = no-end {nothing} (trans (sym (t q)) e)
  by (suc q) (l ∷ [])                  b            e = tt
  by (suc q) (l ∷ k ∷ w)               (leaf j t)   e = ⊥-elim (no-end {k} (sym (snd (same-letter j l (trans (sym (t q)) e)))))
  by (suc q) (just v ∷ k ∷ w)          (goes y _ t) e = no (trans (sym (t q)) e)
    where
    no : {t u : Trace A} → silent t ≡ yields v u → ⊥
    no ()
  by (suc q) (nothing ∷ k ∷ w)         (goes y e₂ t) e = longer q w r , allowed (k ∷ w) q 2 y (subst (_≤ 2) (sym e₂) tt) r
    where
    r : trace q y ≡ as-notes (k ∷ w)
    r = snd (same-letter nothing nothing (trans (sym (t q)) e))
    longer : (q : Nat) (w : Word A) → trace q y ≡ as-notes (k ∷ w) → 2 ≤ length (k ∷ w)
    longer q       (_ ∷ _) r = tt
    longer zero    []      r with step y
    ... | over z = ⊥-elim (no (trans (sym z) e₂))
      where
      no : 0 ≡ 2 → ⊥
      no ()
    ... | moves _ _ _ _ g _ = no-0 (k ∷ []) (trans (sym g) r)
    longer (suc q) []      r with two-last y e₂ q
    ... | l , (z , (one , s)) = alive z q one (snd (same-letter l k (trans (sym s) r)))
