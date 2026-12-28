{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA32C, the hunt in the guard, with an index of the decided keys. It starts with the
-- index of earlier decisions. Its reply is CA31C's reply, with the same probes left, for
-- every number of probes. So CA31C's theorems hold for it too.
--
-- The proofs mention CA31C's hunt. What runs doesn't: only the index's own reply is looked at.
module CA32C.Look where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime using (ID; Decisions; _≤_)
open import CA15E.Assignments using (Assignment; Agrees)
open import CA18B.Hints using (items)
open import CA18B.Justified using (Coveredᵀ)
open import CA19F.Program using (Point)
open import CA19G.Index using (Index)
open import CA20F.Support using (support; read)
open import CA22L.Cost using (Once; price; distinct-once)
open import CA27B.Path using (Asks-all)
open import CA28O.Way using (Decided)
open import CA29S.Meet using (Witness)
open import CA30B.Guard using (alone; alone-covered; alone-asks; alone-meets; some-witness?)
open import CA30C.Path using (bits; follow; same-decision; meets-same)
open import CA30C.Use using (shown)
open import CA31C.Hunt as Hunt using (Reply; a-path; Part; part; Some; carried; Knows; Found; is-path; ways)
import CA31C.Look as Before
open Before using (A-witness)
open import CA32C.Indexed as Indexed using (Says; path; none; stopped; place)
open import CA32C.Same

private variable
  X Y : Set

-- What a reply says, without the path and without the proof
data Outcome : Set where
  a-path none : Nat → Outcome
  stopped     : Outcome

outcome-of : Reply X → Outcome
outcome-of (a-path _ n)    = a-path n
outcome-of (Hunt.none _ n) = none n
outcome-of Hunt.stopped    = stopped

module _ (g : Assignment) (t : Nat) (P : Point) (ks : List ID) (same : ks ≡ support P) (δ : Decisions) where

  -- What runs: the guard, and the index of the earlier decisions
  says : Nat → Says
  says n = Indexed.hunt g n (place (bits δ) (alone t P) (price ks δ) ∷ [])

  private
    once : Once ks
    once = subst Once (sym same) (distinct-once (read (Point.numbers P) (items (Point.sum P))))

    whole : Part ks once 0 g
    whole = part δ (alone t P) (price ks δ) (subst (λ js → Coveredᵀ js (alone t P)) (sym same) (alone-covered t P)) refl

    old : (n : Nat) → Reply (Some ks once 0 g (whole ∷ []))
    old n = Hunt.hunt ks once 0 g n (whole ∷ [])

    as-old : (n : Nat) → Same-says ks once g (whole ∷ []) (says n) (old n)
    as-old n = hunt-same ks once g n _ (whole ∷ []) ((same-decision δ , refl , refl) , tt)

    from : A-witness δ P → Some ks once 0 g (whole ∷ [])
    from (e , a , w) = inl (e , a , subst (λ js → Asks-all e δ (alone t P) js) (sym same) (alone-asks t P δ e w))

    is-witness : (u : Index Bool) (l : Nat) (a : Reply (Some ks once 0 g (whole ∷ []))) → Same-says ks once g (whole ∷ []) (path u l) a → Agrees δ (follow u) × Witness δ (follow u) P
    is-witness u l (a-path _ _) (_ , inl (e , a , q) , h) =
        (λ i b d → trans (h i) (a i b d))
      , λ i k o → meets-same (λ j → sym (h j)) (Point.numbers P) (items (Point.sum P)) i (alone-meets t P δ e (subst (λ js → Asks-all e δ (alone t P) js) same q) i k o)
    is-witness u l (a-path _ _)    (_ , inr () , _)
    is-witness u l (Hunt.none _ _) ()
    is-witness u l Hunt.stopped    ()

    nowhere : (l : Nat) (a : Reply (Some ks once 0 g (whole ∷ []))) → Same-says ks once g (whole ∷ []) (none l) a → A-witness δ P → ⊥
    nowhere l (Hunt.none k _) _ w = k (from w)
    nowhere l (a-path _ _)    ()
    nowhere l Hunt.stopped    ()

    told : (s : Says) (a : Reply (Some ks once 0 g (whole ∷ []))) → Same-says ks once g (whole ∷ []) s a → Reply (A-witness δ P)
    told (path u l) a h = a-path (follow u , is-witness u l a h) l
    told (none l)   a h = Hunt.none (nowhere l a h) l
    told stopped    a h = Hunt.stopped

  look : Nat → Reply (A-witness δ P)
  look n = told (says n) (old n) (as-old n)

  ------------------------------------------------------------------------
  -- The same outcome as CA31C's hunt, with the same probes left

  same-outcome : (n : Nat) → outcome-of (look n) ≡ outcome-of (Before.look 0 g t P ks same δ n)
  same-outcome n = trans (by (says n) (old n) (as-old n)) (sym (outcome-carried _ _ (old n)))
    where
    outcome-carried : (to : X → Y) (back : Y → X) (a : Reply X) → outcome-of (carried to back a) ≡ outcome-of a
    outcome-carried to back (a-path _ _)    = refl
    outcome-carried to back (Hunt.none _ _) = refl
    outcome-carried to back Hunt.stopped    = refl
    by : (s : Says) (a : Reply (Some ks once 0 g (whole ∷ []))) (h : Same-says ks once g (whole ∷ []) s a) → outcome-of (told s a h) ≡ outcome-of a
    by (path _ _) (a-path _ _)    (q , _) = cong a-path q
    by (none _)   (Hunt.none _ _) q       = cong none q
    by stopped    Hunt.stopped    _       = refl
    by (path _ _) (Hunt.none _ _) ()
    by (path _ _) Hunt.stopped    ()
    by (none _)   (a-path _ _)    ()
    by (none _)   Hunt.stopped    ()
    by stopped    (a-path _ _)    ()
    by stopped    (Hunt.none _ _) ()

  -- If it has a path, it is the one that CA31C's probe finds first.
  same-first : (n : Nat) (u : Index Bool) (l : Nat) → says n ≡ path u l → Finds ks once g n (whole ∷ []) u
  same-first n = first-found ks once g n _ (whole ∷ []) ((same-decision δ , refl , refl) , tt)

  ------------------------------------------------------------------------
  -- So what CA31C proves holds here.

  private
    knows-by : (a : Reply X) (b : Reply Y) → outcome-of a ≡ outcome-of b → Knows b → Knows a
    knows-by (a-path _ _)    b               e  h = tt
    knows-by (Hunt.none _ _) b               e  h = tt
    knows-by Hunt.stopped    (a-path _ _)    () h
    knows-by Hunt.stopped    (Hunt.none _ _) () h
    knows-by Hunt.stopped    Hunt.stopped    e  ()

    found-by : (a : Reply X) (b : Reply Y) → outcome-of a ≡ outcome-of b → Found b → Found a
    found-by (a-path _ _)    b               e  h = tt
    found-by (Hunt.none _ _) (a-path _ _)    () h
    found-by (Hunt.none _ _) (Hunt.none _ _) e  ()
    found-by (Hunt.none _ _) Hunt.stopped    e  ()
    found-by Hunt.stopped    (a-path _ _)    () h
    found-by Hunt.stopped    (Hunt.none _ _) e  ()
    found-by Hunt.stopped    Hunt.stopped    e  ()

  -- With as many probes as the guard has ways, it knows.
  look-enough : (n : Nat) → ways (alone t P) ≤ n → Knows (look n)
  look-enough n h = knows-by (look n) (Before.look 0 g t P ks same δ n) (same-outcome n) (Before.look-enough 0 g t P ks same δ n h)

  -- If the guide is a witness, the first probe finds one.
  look-guide : (n : Nat) → Agrees δ g → Witness δ g P → Found (look (suc n))
  look-guide n a w = found-by (look (suc n)) (Before.look 0 g t P ks same δ (suc n)) (same-outcome (suc n)) (Before.look-guide 0 g t P ks same δ n a w)

  -- Whenever it knows, it says what CA30B's decision says.
  look-as-CA30B : (n : Nat) → Knows (look n) → is-path (look n) ≡ shown (some-witness? t P δ)
  look-as-CA30B n = Hunt.as-decided (look n) (some-witness? t P δ)
