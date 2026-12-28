{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32Q, the theorems: the outcome is the ordinary search's, for every offer, solver
-- budget, fuel, number of probes, credit, guide and earlier decisions. The client is CA31Q's,
-- with the same number of probes if the credit is enough, and with none if it isn't.
module CA32Q.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import Kics.Types using (Pairᴸ)
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ)
open import Meaning.Demand using (Ctx; nat; _⊗_; Exp)
open import CA15E.Assignments using (Assignment)
open import CA18B.Hints using (items)
open import CA18B.Justified using (Coveredᵀ)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree)
open import CA19F.Program using (Point)
open import CA20F.Support using (support; read)
open import CA20F.Use using (the-sum's)
open import CA22L.Cost using (Once; price; distinct-once)
open import CA22L.Judge using (has-fuel)
open import CA22O.Right using (same-sum-keys)
open import CA22O.Search using (Made; made)
open import CA22O.Use using (sum-keys; made-on)
open import CA23Q.Use using (whole-one)
open import CA24P.Package using (both-indexes)
open import CA28O.Preset using (route-after; tree-after)
open import CA28O.PresetRight using (same-search)
open import CA28O.Right using (Fits; fits-after)
open import CA28O.Way using (Decided)
open import CA30B.Guard using (alone; alone-covered)
open import CA30C.Use using (shown)
open import CA31B.Settle using (settled-by)
open import CA31C.Hunt as Hunt using (Part; part; Some; Reply; a-path; carried)
open import CA31C.Look using (look)
open import CA31Q.Join using (found?; joined)
import CA31Q.Right as Before
open import CA32C.Cost using (over)
open import CA32C.Indexed as Free using (Says; path; none; stopped)
open import CA32C.Same using (Same-says; hunt-same)
open import CA32Q.Credit using (cost; full-or-stopped; enough-credit; short-credit)
open import CA32Q.Join
open import CA32Q.Metered using (hunt)

private variable
  X Y : Set

private
  -- Settling asks only whether there is a path.
  same-settled : {n : Nat} {A : Set} (b : Bool) (d : Decided X) (d′ : Decided Y) (M : Made n A) → shown d ≡ shown d′ → settled-by b d M ≡ settled-by b d′ M
  same-settled b     d       d′      (made xs cut       us)       h = refl
  same-settled b     d       d′      (made xs exhausted [])       h = refl
  same-settled true  d       d′      (made xs exhausted (_ ∷ _)) h = refl
  same-settled false (inl _) (inl _) (made xs exhausted (_ ∷ _)) h = refl
  same-settled false (inr _) (inr _) (made xs exhausted (_ ∷ _)) h = refl
  same-settled false (inl _) (inr _) (made xs exhausted (_ ∷ _)) ()
  same-settled false (inr _) (inl _) (made xs exhausted (_ ∷ _)) ()

-- Without a credit CA32C's hunt says "path" exactly if CA31C's has one.
module _ (g : Assignment) (t : Nat) (P : Point) (ks : List ID) (same : ks ≡ support P) where

  private
    all-once : Once ks
    all-once = subst Once (sym same) (distinct-once (read (Point.numbers P) (items (Point.sum P))))

    whole : Part ks all-once 0 g
    whole = part [] (alone t P) (price ks []) (subst (λ js → Coveredᵀ js (alone t P)) (sym same) (alone-covered t P)) refl

    old : (n : Nat) → Reply (Some ks all-once 0 g (whole ∷ []))
    old n = Hunt.hunt ks all-once 0 g n (whole ∷ [])

    of-carried : (to : X → Y) (from : Y → X) (a : Reply X) → shown (found? (carried to from a)) ≡ shown (found? a)
    of-carried to from (a-path _ _)    = refl
    of-carried to from (Hunt.none _ _) = refl
    of-carried to from Hunt.stopped    = refl

    of-same : (s : Says) (a : Reply (Some ks all-once 0 g (whole ∷ []))) → Same-says ks all-once g (whole ∷ []) s a → shown (path? s) ≡ shown (found? a)
    of-same (path _ _) (a-path _ _)    _ = refl
    of-same (none _)   (Hunt.none _ _) _ = refl
    of-same stopped    Hunt.stopped    _ = refl
    of-same (path _ _) (Hunt.none _ _) ()
    of-same (path _ _) Hunt.stopped    ()
    of-same (none _)   (a-path _ _)    ()
    of-same (none _)   Hunt.stopped    ()
    of-same stopped    (a-path _ _)    ()
    of-same stopped    (Hunt.none _ _) ()

  same-found : (n : Nat) → shown (path? (Free.hunt g n (start t P ks))) ≡ shown (found? (look 0 g t P ks same [] n))
  same-found n = trans (of-same (Free.hunt g n (start t P ks)) (old n) (hunt-same ks all-once g n _ (whole ∷ []) (((λ _ → refl) , refl , refl) , tt))) (sym (of-carried _ _ (old n)))

module _ (k m n c : Nat) (g : Assignment) where

  private
    module _ (t : Nat) (P : Point) where
      ks = sum-keys true P
      same = same-sum-keys true P

    -- A hunt that says this gives CA31Q's client with so many probes.
    if-says : (n′ : Nat) (t : Nat) (P : Point) (T : Tree (Nat × Nat)) → shown (path? (fst (hunt g n (start t P (ks t P)) c))) ≡ shown (found? (look 0 g t P (ks t P) (same t P) [] n′))
            → capped k m n c g (hints-for t P) T ≡ joined k m n′ 0 g (hints-for t P) T
    if-says n′ t P T h = same-settled (has-fuel (just (ks t P)) m) _ _ (made-on k m true (ks t P) t P) h

  -- CA31Q's client, with all probes or with none
  all-or-none : (t : Nat) (P : Point) (T : Tree (Nat × Nat)) → (capped k m n c g (hints-for t P) T ≡ joined k m n 0 g (hints-for t P) T) ⊎ (capped k m n c g (hints-for t P) T ≡ joined k m 0 0 g (hints-for t P) T)
  all-or-none t P T = by (full-or-stopped g n (start t P (ks t P)) c)
    where
    by : _ → _
    by (inl e) = inl (if-says n t P T (trans (cong (λ s → shown (path? s)) e) (same-found g t P (ks t P) (same t P) n)))
    by (inr e) = inr (if-says 0 t P T (cong (λ s → shown (path? s)) e))

  capped-right : (w : Route) (T : Tree (Nat × Nat)) → Fits w T → capped k m n c g w T ≡ search m [] T
  capped-right plain           T h = refl
  capped-right (hints-for t P) T h = by (all-or-none t P T)
    where
    by : _ → _
    by (inl e) = trans e (Before.joined-right k m n 0 g (hints-for t P) T h)
    by (inr e) = trans e (Before.joined-right k m 0 0 g (hints-for t P) T h)

  module _ {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions) where

    -- Answers, order, repetitions and status
    ask-capped-right : ask-capped k m n c g o s γ δ ≡ search m δ (tree o s γ)
    ask-capped-right = trans (capped-right (route-after δ (route o s γ)) (tree-after δ (tree o s γ)) (fits-after o s γ δ)) (sym (same-search δ m (tree o s γ)))

-- The same reply for any two solver budgets, numbers of probes, credits and guides
same-reply : (k k′ m n n′ c c′ : Nat) (g g′ : Assignment) {Δ : Ctx} {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) (δ : Decisions)
           → ask-capped k m n c g o s γ δ ≡ ask-capped k′ m n′ c′ g′ o s γ δ
same-reply k k′ m n n′ c c′ g g′ o s γ δ = trans (ask-capped-right k m n c g o s γ δ) (sym (ask-capped-right k′ m n′ c′ g′ o s γ δ))

------------------------------------------------------------------------
-- How the reply comes about. The credit is enough for the whole hunt, with `d` left: CA31Q's
-- client with these probes. It isn't: CA31Q's client without a probe, which is the landed one
-- that settles at once (CA23Q). None of these needs a premise about the tree.

module _ (k m n : Nat) (g : Assignment) (t : Nat) (P : Point) (T : Tree (Nat × Nat)) where

  private
    ks′ = sum-keys true P
    line = start t P ks′
    M = made-on k m true ks′ t P

  with-enough : (d : Nat) → capped k m n (over g (cost g) n line + d) g (hints-for t P) T ≡ joined k m n 0 g (hints-for t P) T
  with-enough d = same-settled (has-fuel (just ks′) m) _ _ M
    (trans (cong (λ s → shown (path? (fst s))) (enough-credit g n line d)) (same-found g t P ks′ (same-sum-keys true P) n))

  with-less : (c : Nat) → suc c ≤ over g (cost g) n line → capped k m n c g (hints-for t P) T ≡ whole-one k m both-indexes the-sum's (hints-for t P) T
  with-less c h = trans (same-settled (has-fuel (just ks′) m) _ (found? (look 0 g t P ks′ (same-sum-keys true P) [] 0)) M (cong (λ s → shown (path? (fst s))) (short-credit g n line c h)))
    (Before.no-probe k m 0 g (hints-for t P) T)

-- Without a probe too
no-probe : (k m c : Nat) (g : Assignment) (w : Route) (T : Tree (Nat × Nat)) → capped k m 0 c g w T ≡ whole-one k m both-indexes the-sum's w T
no-probe k m c g plain           T = refl
no-probe k m c g (hints-for t P) T = trans (same-settled (has-fuel (just (sum-keys true P)) m) _ (found? (look 0 g t P (sum-keys true P) (same-sum-keys true P) [] 0)) (made-on k m true (sum-keys true P) t P) refl)
  (Before.no-probe k m 0 g (hints-for t P) T)
