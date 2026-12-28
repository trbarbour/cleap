{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31H, the theorems: for every way to cut a list of numbers into chunks, the replies are
-- those of the whole batch, in the same places. The first pages need the first chunks only.
module CA31H.Exact where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong)
open import Kics.Runtime using (Decisions ; _≤_)
open import CA14C.Program using (Keys ; map)
open import CA15C.Finite using (size)
open import CA19B.Plan using (Plan ; tree)
open import CA22G.Exact using (_!_)
open import CA25F.Exact using (successes)
open import CA25F.Select using (Won)
open import CA29G.Route using (solved ; routed)
open import CA30H.Batch using (routed-all)
open import CA30H.Exact using (batch-exact ; batch-successes)
open import CA31H.Chunks

private variable
  A B : Set

------------------------------------------------------------------------
-- 1. Lists

map-++ : (g : A → B) (as bs : List A) → map g (as ++ bs) ≡ map g as ++ map g bs
map-++ g []       bs = refl
map-++ g (a ∷ as) bs = cong (g a ∷_) (map-++ g as bs)

parted : (n : Nat) (as : List A) → taken n as ++ dropped n as ≡ as
parted zero    as       = refl
parted (suc n) []       = refl
parted (suc n) (a ∷ as) = cong (a ∷_) (parted n as)

-- Every number is in a chunk, once, and in its place.
chunks-join : (s skip : Nat) (as : List A) → joined (chunks-from s skip as) ≡ dropped skip as
chunks-join s zero       []       = refl
chunks-join s (suc skip) []       = refl
chunks-join s zero       (a ∷ as) = cong (a ∷_) (trans (cong (taken s as ++_) (chunks-join s s as)) (parted s as))
chunks-join s (suc skip) (_ ∷ as) = chunks-join s skip as

-- No chunk is larger than was asked for.
All-within : Nat → List (Chunk A) → Set
All-within n []       = ⊤
All-within n (c ∷ cs) = (size (all-of c) ≤ n) × All-within n cs

taken-within : (n : Nat) (as : List A) → size (taken n as) ≤ n
taken-within zero    as       = tt
taken-within (suc n) []       = tt
taken-within (suc n) (_ ∷ as) = taken-within n as

chunks-within : (s skip : Nat) (as : List A) → All-within (suc s) (chunks-from s skip as)
chunks-within s zero       []       = tt
chunks-within s (suc skip) []       = tt
chunks-within s zero       (a ∷ as) = taken-within s as , chunks-within s s as
chunks-within s (suc skip) (_ ∷ as) = chunks-within s skip as

------------------------------------------------------------------------
-- 2. Any batch that answers each question on its own may be cut anywhere.

module _ {Q R : Set} (batch : List Q → List R) (alone : Q → R) (each : (qs : List Q) → batch qs ≡ map alone qs) where

  cut-anywhere : (cs : List (Chunk Q)) → flat (map (λ c → batch (all-of c)) cs) ≡ batch (joined cs)
  cut-anywhere cs = trans (go cs) (sym (each (joined cs)))
    where
    two : {as as′ bs bs′ : List R} → as ≡ as′ → bs ≡ bs′ → as ++ bs ≡ as′ ++ bs′
    two refl refl = refl
    go : (cs : List (Chunk Q)) → flat (map (λ c → batch (all-of c)) cs) ≡ map alone (joined cs)
    go []       = refl
    go (c ∷ cs) = trans (two (each (all-of c)) (go cs)) (sym (map-++ alone (all-of c) (joined cs)))

------------------------------------------------------------------------
-- 3. CA30H's batch

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  as-map : (bs : Blocks m ws δ f p) (cs : List (Chunk Nat)) → pages m ws δ f p bs cs ≡ kept-pages m ws δ f p bs cs
  as-map bs []       = refl
  as-map bs (c ∷ cs) = cong (_ ∷_) (as-map bs cs)

  -- For every cut, and any solved blocks
  chunked-exact : (bs : Blocks m ws δ f p) (cs : List (Chunk Nat)) → chunked m ws δ f p bs cs ≡ routed-all m ws δ f p bs (joined cs)
  chunked-exact bs cs = trans (cong flat (as-map bs cs)) (cut-anywhere (routed-all m ws δ f p bs) (routed m ws δ f p bs) (batch-exact m ws δ f p bs) cs)

  cuts-agree : (bs : Blocks m ws δ f p) (cs ds : List (Chunk Nat)) → joined cs ≡ joined ds → chunked m ws δ f p bs cs ≡ chunked m ws δ f p bs ds
  cuts-agree bs cs ds e = trans (chunked-exact bs cs) (trans (cong (routed-all m ws δ f p bs) e) (sym (chunked-exact bs ds)))

  -- For the program: the size of the chunks doesn't change a reply.
  in-chunks-exact : (s : Nat) (ks : List Nat) → in-chunks m ws δ f p s ks ≡ routed-all m ws δ f p (solved m ws δ f p) ks
  in-chunks-exact s ks = trans (chunked-exact (solved m ws δ f p) (one-more-than s ks)) (cong (routed-all m ws δ f p (solved m ws δ f p)) (chunks-join s 0 ks))

  in-kept-chunks-exact : (s : Nat) (ks : List Nat) → in-kept-chunks m ws δ f p s ks ≡ in-chunks m ws δ f p s ks
  in-kept-chunks-exact s ks = cong flat (sym (as-map (solved m ws δ f p) (one-more-than s ks)))

  -- So they are the search's own successes with these numbers.
  in-chunks-successes : (s : Nat) (ks : List Nat) → in-chunks m ws δ f p s ks ≡ map (successes m ws f δ (tree p) !_) ks
  in-chunks-successes s ks = trans (in-chunks-exact s ks) (batch-successes m ws δ f p ks)

  -- A reader that stops after n pages has the whole batch's replies to the first n chunks, and
  -- the later chunks aren't needed for them.
  stop-early : (bs : Blocks m ws δ f p) (n : Nat) (cs : List (Chunk Nat)) → flat (taken n (pages m ws δ f p bs cs)) ≡ routed-all m ws δ f p bs (joined (taken n cs))
  stop-early bs n cs = trans (cong flat (first n cs)) (chunked-exact bs (taken n cs))
    where
    first : (n : Nat) (cs : List (Chunk Nat)) → taken n (pages m ws δ f p bs cs) ≡ pages m ws δ f p bs (taken n cs)
    first zero    cs       = refl
    first (suc n) []       = refl
    first (suc n) (c ∷ cs) = cong (_ ∷_) (first n cs)
