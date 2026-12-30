{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA35L, any two versions of one question. Lookups and clears may have come in any order,
-- also in sibling sessions, and at any two limits. A way that was noted for the one names the
-- same part in the other (`any-version`). So a wish needn't know which version is the newer one,
-- nor whether they come from each other at all.
module CA35L.Versions where

open import Kics.Base
open import Agda.Builtin.Nat using (_<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions)
open import CA14C.Program using (Keys ; Bits)
open import CA18D.Word using (shut)
open import CA22H.Index using (start)
open import CA25F.Select using (Path)
open import CA27G.Exact using (Marks ; Holds ; find-right ; opened-sound ; Sound ; sound ; seat-holds)
open import CA27G.Index
open import CA28Q.Bounded
open import CA28Q.Exact using (dropped-holds ; request-in ; request-out)
open import CA28Q.Forks using (Step ; number ; drop ; stepped)
open import CA34L.Tidy using (normal-in)
open import CA35L.Carry using (note-in)
open import CA35L.Noted

private variable
  A : Set

-- One session after the other, each from the one before
through : {m : Nat} → List Step → Bounded A m → Bounded A m
through []       S = S
through (e ∷ es) S = through es (snd (stepped e S))

module _ {A : Set} (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  private
    fs : Bits m
    fs = first-open m ws (start m ws δ)

    at-start : Session A m
    at-start = opened m ws f δ t

    -- The successful paths
    all-found : List (Path A)
    all-found = Bounded.found (bounded-by 0 m ws f δ t)

    marks : Marks m ws (shut δ) fs
    marks = of (opened-sound m ws f δ t)
      where
      of : {S : Session A m} → Sound m ws f δ t S → Marks m ws (shut δ) (Session.opens S)
      of (sound _ _ q _) = q

  -- What each version keeps to
  data Version : Bounded A m → Set where
    version : {l s u : Nat} (h : Held A m fs) → Holds m fs ws all-found h → Kinds m fs ws all-found h → Version (bounded l all-found s u (session ws δ fs h))

  first-version : (l : Nat) → Version (bounded-by l m ws f δ t)
  first-version l = version _ (seat-holds m fs ws (ready all-found)) (seat-kinds m fs ws all-found (ready all-found))

  next-version : (e : Step) (S : Bounded A m) → Version S → Version (snd (stepped e S))
  next-version (number k) S V@(version {l} {s} {u} h g q) = by (k < s) refl
    where
    i = session ws δ fs h
    longer : (r : Room) (n : Nat) → Version (snd (settled r n S (ask i k)))
    longer fits        n = version _ (snd (find-right m fs δ ws (shut δ) (λ _ → refl) marks all-found h g k)) (find-kinds m fs δ ws all-found h g q k)
    longer nothing-new n = V
    longer full        n = V
    by : (b : Bool) → (k < s) ≡ b → Version (snd (request S k))
    by true  e = subst (λ r → Version (snd r)) (sym (request-in S k e)) (longer (room (adding i k) u l) (adding i k))
    by false e = subst (λ r → Version (snd r)) (sym (request-out S k e)) V
  next-version (drop bs)  _ (version h g q) = version _ (dropped-holds m fs ws bs all-found h g) (dropped-kinds m fs ws bs all-found all-found h q)

  any-later : (es : List Step) (S : Bounded A m) → Version S → Version (through es S)
  any-later []       S V = V
  any-later (e ∷ es) S V = any-later es _ (next-version e S V)

  -- Noted in S, a way has in S′ the normal form of what was asked, and gives up the same.
  between : (S S′ : Bounded A m) → Version S → Version S′ → (bs : List Bool)
          → (normal-in (Bounded.index S′) (note-in (Bounded.index S) bs) ≡ normal-in (Bounded.index S′) bs) × (evict (note-in (Bounded.index S) bs) S′ ≡ evict bs S′)
  between _ _ (version h _ q) (version {l} {s} {u} h′ _ q′) bs = carried m fs h h′ alike bs , cong (λ d → again (session ws δ fs d)) (carried-drops m fs ws all-found h h′ alike bs)
    where
    alike = kinds-agree m fs ws all-found h h′ q q′
    again : Session A m → Bounded A m
    again i = bounded l all-found s (places i) i

  any-version : (l l′ : Nat) (es es′ : List Step) (bs : List Bool)
              → evict (note-in (Bounded.index (through es (bounded-by l m ws f δ t))) bs) (through es′ (bounded-by l′ m ws f δ t)) ≡ evict bs (through es′ (bounded-by l′ m ws f δ t))
  any-version l l′ es es′ bs = snd (between _ _ (any-later es _ (first-version l)) (any-later es′ _ (first-version l′)) bs)
