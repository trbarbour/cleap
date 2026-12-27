{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26J, every word is met on the way of a real search. For a word w there is a tree
-- whose search by rounds makes `length w + 1` transitions without an answer, and then
-- exactly those of w, and is over.
--
-- The tree is a comb. Its choices are all open and their names differ, so each puts one leaf
-- aside. The leaves are answers and failures, one for each letter. The first leaf, which is
-- reached last on the way down, is a failure that isn't in the word.
module CA26J.Reached where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; length)
open import CA11J.Rounds
open import CA11J.RoundsStores using (Keeping; list; SessionIn; more-in; by-rounds-in)
open import CA11J.RoundsStoresCertified using (more-alike; opened-alike-in)
open import CA14G.Machine using (module Keep)
open import CA19J.Runs using (stepped; stepped-+; +-suc; +-zero; ≤-trans)
open import CA20J.Checkpoint using (to-the-last)
open import CA23C.Trace using (Trace; ended; going; silent; yields; add; trace; told; up-to)
open import CA23C.Exact as Listed using ()
open import CA24C.Observed using (notes)
open import CA24C.Exact using (notes-alike)
open import CA26J.Words

private variable
  A : Set

------------------------------------------------------------------------
-- Transitions without an answer

Quiet : Nat → Session A → Session A → Set
Quiet zero    x y = x ≡ y
Quiet (suc T) x y = Σ _ λ z → (state-of x ≡ cut) × ((stepped 1 x ≡ ([] , z)) × Quiet T z y)

quiet-on : (T U : Nat) {x y z : Session A} → Quiet T x y → Quiet U y z → Quiet (T + U) x z
quiet-on zero    U refl              b = b
quiet-on (suc T) U (z , (c , (e , a))) b = z , (c , (e , quiet-on T U a b))

quiet-steps : (T : Nat) {x y : Session A} → Quiet T x y → stepped T x ≡ ([] , y)
quiet-steps zero    {session _ _} refl              = refl
quiet-steps (suc T) {x}           (z , (_ , (e , a))) = trans (stepped-+ 1 T x) (trans (cong (λ m → (fst m ++ fst (stepped T (snd m))) , snd (stepped T (snd m))) e) (quiet-steps T a))

silents : Nat → Trace A → Trace A
silents zero    t = t
silents (suc T) t = silent (silents T t)

quiet-notes : (T q : Nat) {x y : Session A} → Quiet T x y → trace (T + q) x ≡ silents T (trace q y)
quiet-notes zero    q refl                  = refl
quiet-notes (suc T) q {x} (z , (c , (e , a))) = trans (cong (λ st → told st (suc (T + q)) x) c) (trans (cong (λ m → add (fst m) (trace (T + q) (snd m))) e) (cong silent (quiet-notes T q a)))

------------------------------------------------------------------------
-- The comb

name : Nat → ID
name zero    = []
name (suc n) = false ∷ name n

comb : Tree A → List (Tree A) → Tree A
comb t []       = t
comb t (u ∷ us) = comb (choice (name (length us)) t u) us

leaf-of : Maybe A → Tree A
leaf-of nothing  = fail
leaf-of (just v) = ret v

leaves : Word A → List (Tree A)
leaves []      = []
leaves (l ∷ w) = leaf-of l ∷ leaves w

private
  trees : List (Item A) → List (Tree A)
  trees []               = []
  trees (item _ _ t ∷ p) = t ∷ trees p

  -- No name from the j-th on is decided.
  Open : Nat → Decisions → Set
  Open j δ = (k : Nat) → j ≤ k → decided (name k) δ ≡ nothing

  other-name : (k j : Nat) → suc j ≤ k → sameID (name k) (name j) ≡ false
  other-name (suc k) zero    l = refl
  other-name (suc k) (suc j) l = other-name k j l

  still-open : (j : Nat) (b : Bool) (δ : Decisions) → Open j δ → Open (suc j) ((name j , b) ∷ δ)
  still-open j b δ o k l = by (sameID (name k) (name j)) refl
    where
    lower : (j k : Nat) → suc j ≤ k → j ≤ k
    lower zero    k       l = tt
    lower (suc j) (suc k) l = lower j k l
    by : (s : Bool) → sameID (name k) (name j) ≡ s → decided (name k) ((name j , b) ∷ δ) ≡ nothing
    by s e with sameID (name k) (name j) | other-name k j l
    ... | .false | refl = o k (lower j k l)

  record Down (t : Tree A) (us : List (Tree A)) (m : Nat) (from : Session A) : Set where
    constructor down
    field
      path  : Decisions
      aside : List (Item A)
      quiet : Quiet (length us) from (session (item m path t ∷ aside) [])
      these : trees aside ≡ us
      free  : Open (length us) path

  one-choice : (m j : Nat) (δ : Decisions) (t u : Tree A) (p : List (Item A)) → decided (name j) δ ≡ nothing
             → stepped 1 (session (item (suc m) δ (choice (name j) t u) ∷ p) []) ≡ ([] , session (item m ((name j , false) ∷ δ) t ∷ item m ((name j , true) ∷ δ) u ∷ p) [])
  one-choice m j δ t u p e = cong (λ d → paused (Keep.search′ 0 (Keep.advanceC d [] [] (suc m) δ (name j) t u p))) e

  -- On the way down each leaf but the first is put aside, the last one at the bottom.
  descend : (t : Tree A) (us : List (Tree A)) (m : Nat) → Down t us m (session (item (length us + m) [] (comb t us) ∷ []) [])
  descend t []       m = down [] [] refl refl λ _ _ → refl
  descend t (u ∷ us) m = by (subst (λ n → Down (choice (name (length us)) t u) us (suc m) (session (item n [] (comb t (u ∷ us)) ∷ []) [])) (+-suc (length us) m) (descend (choice (name (length us)) t u) us (suc m)))
    where
    j = length us
    x = session (item (suc (j + m)) [] (comb t (u ∷ us)) ∷ []) []
    one-more : j + 1 ≡ suc j
    one-more = trans (+-suc j 0) (cong suc (+-zero j))
    by : Down (choice (name j) t u) us (suc m) x → Down t (u ∷ us) m x
    by (down δ p a e o) = down ((name j , false) ∷ δ) (item m ((name j , true) ∷ δ) u ∷ p)
      (subst (λ T → Quiet T x (session (item m ((name j , false) ∷ δ) t ∷ item m ((name j , true) ∷ δ) u ∷ p) [])) one-more
        (quiet-on j 1 a (_ , (refl , (one-choice m j δ t u p (o j (≤-refl j)) , refl)))))
      (cong (u ∷_) e) (still-open j false δ o)

  -- Leaves that are put aside are read one by one.
  in-order : (w : Word A) (p : List (Item A)) → trees p ≡ leaves w → (q : Nat) → trace q (session p []) ≡ up-to q (as-notes w)
  in-order []            []                      e  q       = refl
  in-order []            (_ ∷ _)                 () q
  in-order (_ ∷ _)       []                      () q
  in-order (nothing ∷ w) (_ ∷ _)                 e  zero    = refl
  in-order (just _ ∷ w)  (_ ∷ _)                 e  zero    = refl
  in-order (nothing ∷ w) (item n δ fail ∷ p)     e  (suc q) = cong silent (in-order w p (cong (λ { [] → [] ; (_ ∷ ts) → ts }) e) q)
  in-order (just v ∷ w)  (item n δ (ret u) ∷ p)  e  (suc q) = trans (cong (λ v → yields v (trace q (session p []))) (cong first e)) (cong (yields v) (in-order w p (cong (λ { [] → [] ; (_ ∷ ts) → ts }) e) q))
    where
    first : List (Tree _) → _
    first (ret z ∷ _) = z
    first _           = u
  in-order (nothing ∷ w) (item n δ (ret u) ∷ p)      () q
  in-order (nothing ∷ w) (item n δ (choice _ _ _) ∷ p) () q
  in-order (just v ∷ w)  (item n δ fail ∷ p)         () q
  in-order (just v ∷ w)  (item n δ (choice _ _ _) ∷ p) () q

------------------------------------------------------------------------
-- The search for a word, and where the word begins

search-for : Word A → Tree A
search-for w = comb fail (leaves w)

-- The limit of its first round, and the stored number of the place.
limit place-of : Word A → Nat
limit w    = length w
place-of w = suc (length w)

-- The session of either store after that many transitions of the search, from its beginning.
at-place : (h : Keeping) (w : Word A) → SessionIn h A
at-place h w = snd (more-in h (place-of w answers-within place-of w) (by-rounds-in h (limit w) (search-for w)))

private
  leaves-many : (w : Word A) → length (leaves w) ≡ length w
  leaves-many []      = refl
  leaves-many (_ ∷ w) = cong suc (leaves-many w)

  record There (w : Word A) : Set where
    constructor there
    field
      items : List (Item _)
      quiet : Quiet (place-of w) (by-rounds (limit w) (search-for w)) (session items [])
      these : trees items ≡ leaves w

  go : (w : Word A) → There w
  go w = by (descend fail (leaves w) 0)
    where
    n = length (leaves w)
    start : session (item (n + 0) [] (search-for w) ∷ []) [] ≡ by-rounds (limit w) (search-for w)
    start = cong (λ m → session (item m [] (search-for w) ∷ []) []) (trans (+-zero n) (leaves-many w))
    by : Down fail (leaves w) 0 (session (item (n + 0) [] (search-for w) ∷ []) []) → There w
    by (down δ p a e _) = there p
      (subst (λ T → Quiet T (by-rounds (limit w) (search-for w)) (session p [])) (trans (+-suc n 0) (cong suc (trans (+-zero n) (leaves-many w))))
        (quiet-on n 1 (subst (λ x → Quiet n x (session (item 0 δ fail ∷ p) [])) start a) (_ , (refl , (refl , refl))))) e

module _ (h : Keeping) (w : Word A) where

  -- From the place on, the notes are the word. No answer came before it.
  at-place-is : (q : Nat) → notes h q (at-place h w) ≡ up-to q (as-notes w)
  at-place-is q = by (go w)
    where
    x₀ = by-rounds (limit w) (search-for w)
    r  = place-of w answers-within place-of w
    by : There w → notes h q (at-place h w) ≡ up-to q (as-notes w)
    by (there p a e) = trans (notes-alike h q _ _ (snd (more-alike h r _ _ (opened-alike-in h (limit w) (search-for w)))))
      (trans (cong (λ m → trace q (snd m)) (trans (to-the-last (place-of w) (place-of w) x₀ (≤-refl (place-of w))) (quiet-steps (place-of w) {x₀} {session p []} a))) (in-order w p e q))

  nothing-before : fst (more-in h (place-of w answers-within place-of w) (by-rounds-in h (limit w) (search-for w))) ≡ []
  nothing-before = by (go w)
    where
    x₀ = by-rounds (limit w) (search-for w)
    r  = place-of w answers-within place-of w
    by : There w → fst (more-in h r (by-rounds-in h (limit w) (search-for w))) ≡ []
    by (there p a e) = trans (fst (more-alike h r _ _ (opened-alike-in h (limit w) (search-for w))))
      (cong fst (trans (to-the-last (place-of w) (place-of w) x₀ (≤-refl (place-of w))) (quiet-steps (place-of w) {x₀} {session p []} a)))

  -- From the beginning of the search they are the word after so many silent transitions.
  from-the-beginning : (q : Nat) → notes h (place-of w + q) (by-rounds-in h (limit w) (search-for w)) ≡ silents (place-of w) (up-to q (as-notes w))
  from-the-beginning q = by (go w)
    where
    by : There w → notes h (place-of w + q) (by-rounds-in h (limit w) (search-for w)) ≡ silents (place-of w) (up-to q (as-notes w))
    by (there p a e) = trans (notes-alike h (place-of w + q) _ _ (opened-alike-in h (limit w) (search-for w)))
      (trans (quiet-notes (place-of w) q {by-rounds (limit w) (search-for w)} {session p []} a) (cong (silents (place-of w)) (in-order w p e q)))

------------------------------------------------------------------------
-- A session that shows a word, and two that do for each word

-- For every number of transitions.
_shows-in_ : {h : Keeping} → SessionIn h A → (w : Word A) → Set
_shows-in_ {h = h} x w = (q : Nat) → notes h q x ≡ up-to q (as-notes w)

pad : Nat → Word A → Word A
pad zero    w = w
pad (suc n) w = nothing ∷ pad n w

private
  twice : (q m : Nat) (t : Trace A) → q ≤ m → up-to q (up-to m t) ≡ up-to q t
  twice q       m       ended        l = refl
  twice zero    zero    going        l = refl
  twice zero    (suc m) going        l = refl
  twice (suc q) (suc m) going        l = refl
  twice zero    zero    (silent t)   l = refl
  twice zero    (suc m) (silent t)   l = refl
  twice (suc q) (suc m) (silent t)   l = cong silent (twice q m t l)
  twice zero    zero    (yields v t) l = refl
  twice zero    (suc m) (yields v t) l = refl
  twice (suc q) (suc m) (yields v t) l = cong (yields v) (twice q m t l)

  under-silents : (P q m : Nat) (t : Trace A) → q ≤ m → up-to q (silents P (up-to m t)) ≡ up-to q (silents P t)
  under-silents zero    q       m t l = twice q m t l
  under-silents (suc P) zero    m t l = refl
  under-silents (suc P) (suc q) m t l = cong silent (under-silents P q m t (lower q m l))
    where
    lower : (q m : Nat) → suc q ≤ m → q ≤ m
    lower zero    m       l = tt
    lower (suc q) (suc m) l = lower q m l

  padded : (P : Nat) (w : Word A) → as-notes (pad P w) ≡ silents P (as-notes w)
  padded zero    w = refl
  padded (suc P) w = cong silent (padded P w)

module _ (h : Keeping) (w : Word A) where

  place-shows : _shows-in_ {h = h} (at-place h w) w
  place-shows = at-place-is h w

  -- The search from its beginning shows w after the silent transitions of the way.
  beginning-shows : _shows-in_ {h = h} (by-rounds-in h (limit w) (search-for w)) (pad (place-of w) w)
  beginning-shows q = trans (notes-alike h q x₀ y₀ a) (trans (sym (Listed.up-to-is q (P + q) y₀ (behind P q))) (trans (cong (up-to q) (trans (sym (notes-alike h (P + q) x₀ y₀ a)) (from-the-beginning h w q)))
      (trans (under-silents P q q (as-notes w) (≤-refl q)) (cong (up-to q) (sym (padded P w))))))
    where
    P  = place-of w
    x₀ = by-rounds-in h (limit w) (search-for w)
    y₀ = by-rounds (limit w) (search-for w)
    a  = opened-alike-in h (limit w) (search-for w)
    behind : (P q : Nat) → q ≤ P + q
    behind zero    q = ≤-refl q
    behind (suc P) q = ≤-suc q (P + q) (behind P q)
