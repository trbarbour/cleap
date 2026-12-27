{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28B, the limit: a solver budget after which no check changes. If a check may look at
-- as many constraints as the longest announcement has, it always looks at all it is told of,
-- and owes nothing afterwards. So all larger budgets make the same report, field for field.
--
-- There are two such limits. `longest` is the least one that this argument gives: it goes
-- through the ordinary search and takes the longest announcement there. `quick-limit` reads
-- only the heights of the numbers in the sum, and is at least as large.
module CA28B.Limit where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; height)
open import Kics.Types
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx)
open import CA13H.Language using (Problem) renaming (Var to Unknown)
open import CA13H.Store using (Store; tell)
open import CA13H.Query using (Progress; run; run-rest)
open import CA15E.Prune
open import CA15E.Sound using (begin)
open import CA18B.Hints hiding (same) renaming (plain to unhinted)
open import CA18B.Numbers using (Bits; greater)
open import CA19F.Program using (Point)
open import CA22L.Cost using (Once)
open import CA25A.Right using (reach; height; bits-short)
open import CA25A.Twins using (count-of; told-lone)

------------------------------------------------------------------------
-- 1. Numbers

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-plus : (a b : Nat) → b ≤ (a + b)
  ≤-plus zero    b = ≤-refl b
  ≤-plus (suc a) b = ≤-suc b (a + b) (≤-plus a b)

  ≤-more : (a b : Nat) → a ≤ (a + b)
  ≤-more zero    b = tt
  ≤-more (suc a) b = ≤-more a b

  least : (a b c : Nat) → a ≤ c → b ≤ c → greater a b ≤ c
  least zero    b       c       p q = q
  least (suc a) zero    c       p q = p
  least (suc a) (suc b) (suc c) p q = least a b c p q

  -- What is below holds of both parts.
  left-of : (a b c : Nat) → greater a b ≤ c → a ≤ c
  left-of zero    b       c       p = tt
  left-of (suc a) zero    c       p = p
  left-of (suc a) (suc b) (suc c) p = left-of a b c p

  right-of : (a b c : Nat) → greater a b ≤ c → b ≤ c
  right-of zero    b       c       p = p
  right-of (suc a) zero    c       p = tt
  right-of (suc a) (suc b) (suc c) p = right-of a b c p

------------------------------------------------------------------------
-- 2. One check that may look at everything

module _ (n : Nat) where

  same-run : (k l : Nat) (σ : Store n) (cs : Problem n) → count-of cs ≤ k → count-of cs ≤ l → run n k σ cs ≡ run n l σ cs
  same-run k       l       σ []       p q = refl
  same-run (suc k) (suc l) σ (c ∷ cs) p q = by (tell n σ c)
    where
    by : (r : Maybe (Store n)) → run-rest n k r cs ≡ run-rest n l r cs
    by nothing  = refl
    by (just τ) = same-run k l τ cs p q

  same-looks : (k l : Nat) (σ : Store n) (cs : Problem n) → count-of cs ≤ k → count-of cs ≤ l → looks n k σ cs ≡ looks n l σ cs
  same-looks k       l       σ []       p q = refl
  same-looks (suc k) (suc l) σ (c ∷ cs) p q = cong suc (by (tell n σ c))
    where
    by : (r : Maybe (Store n)) → looks-rest n k r cs ≡ looks-rest n l r cs
    by nothing  = refl
    by (just τ) = same-looks k l τ cs p q

  -- After it nothing is owed.
  data Clear : Checked n → Set where
    stops : Clear refuted
    owes-nothing : (σ : Store n) → Clear (open-as (known σ []))

  clear : (k : Nat) (σ : Store n) (cs : Problem n) → count-of cs ≤ k → Clear (result (run n k σ cs))
  clear k       σ []       p = owes-nothing σ
  clear (suc k) σ (c ∷ cs) p = by (tell n σ c)
    where
    by : (r : Maybe (Store n)) → Clear (result (run-rest n k r cs))
    by nothing  = stops
    by (just τ) = clear k τ cs p

------------------------------------------------------------------------
-- 3. The whole search

module _ (n : Nat) (key : Unknown n → ID) {A : Set} where

  private
    news : ID → Bool → Problem n
    news i b = bindings key i b (vars n)

  -- The longest announcement that the ordinary search meets, a hint or a decision
  longest  : Nat → Decisions → Hinted n A → Nat
  longestC : Maybe Bool → Nat → Decisions → ID → Hinted n A → Hinted n A → Nat
  longest m δ (ret _)        = zero
  longest m δ (choice i l r) = longestC (decided i δ) m δ i l r
  longest m δ fail           = zero
  longest m δ (under cs h)   = greater (count-of cs) (longest m δ h)
  longestC (just false) m       δ i l r = longest m δ l
  longestC (just true)  m       δ i l r = longest m δ r
  longestC nothing      zero    δ i l r = zero
  longestC nothing      (suc m) δ i l r = greater (greater (count-of (news i false)) (longest m ((i , false) ∷ δ) l))
                                                  (greater (count-of (news i true))  (longest m ((i , true) ∷ δ) r))

  module _ (k l : Nat) where

    private
      same  : (m : Nat) (δ : Decisions) (σ : Store n) (h : Hinted n A) → longest m δ h ≤ k → longest m δ h ≤ l
            → prune n key k m δ (known σ []) h ≡ prune n key l m δ (known σ []) h
      sameC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (σ : Store n) (i : ID) (g h : Hinted n A) → longestC c m δ i g h ≤ k → longestC c m δ i g h ≤ l
            → pruneC n key k c m δ (known σ []) i g h ≡ pruneC n key l c m δ (known σ []) i g h
      sameE : (m : Nat) (δ : Decisions) (σ : Store n) (cs : Problem n) (h : Hinted n A) → greater (count-of cs) (longest m δ h) ≤ k → greater (count-of cs) (longest m δ h) ≤ l
            → enter n key k m δ (known σ []) cs h ≡ enter n key l m δ (known σ []) cs h
      sameA : (c : Checked n) → Clear n c → (m : Nat) (δ : Decisions) (h : Hinted n A) → longest m δ h ≤ k → longest m δ h ≤ l
            → enterC n key k c m δ h ≡ enterC n key l c m δ h
      same m δ σ (ret _)        p q = refl
      same m δ σ (choice i g h) p q = cong visit (sameC (decided i δ) m δ σ i g h p q)
      same m δ σ fail           p q = refl
      same m δ σ (under cs h)   p q = sameE m δ σ cs h p q
      sameC (just false) m       δ σ i g h p q = same m δ σ g p q
      sameC (just true)  m       δ σ i g h p q = same m δ σ h p q
      sameC nothing      zero    δ σ i g h p q = refl
      sameC nothing      (suc m) δ σ i g h p q = trans (cong (λ R → beside R (enter n key k m δ₁ (known σ []) (news i true) h)) (sameE m δ₀ σ (news i false) g (left-of a b k p) (left-of a b l q)))
                                                       (cong (beside (enter n key l m δ₀ (known σ []) (news i false) g)) (sameE m δ₁ σ (news i true) h (right-of a b k p) (right-of a b l q)))
        where
        δ₀ = (i , false) ∷ δ
        δ₁ = (i , true) ∷ δ
        a = greater (count-of (news i false)) (longest m δ₀ g)
        b = greater (count-of (news i true))  (longest m δ₁ h)
      sameE m δ σ cs h p q = trans (cong (λ a → look-at a (enterC n key k (result (run n k σ cs)) m δ h)) (same-looks n k l σ cs p₁ q₁))
        (cong (look-at (looks n l σ cs)) (trans (sameA (result (run n k σ cs)) (clear n k σ cs p₁) m δ h (right-of (count-of cs) (longest m δ h) k p) (right-of (count-of cs) (longest m δ h) l q))
          (cong (λ r → enterC n key l (result r) m δ h) (same-run n k l σ cs p₁ q₁))))
        where
        p₁ = left-of (count-of cs) (longest m δ h) k p
        q₁ = left-of (count-of cs) (longest m δ h) l q
      sameA .refuted                  stops            m δ h p q = refl
      sameA .(open-as (known σ [])) (owes-nothing σ) m δ h p q = same m δ σ h p q

    -- Two budgets that aren't below the longest announcement make one report.
    same-report : (m : Nat) (h : Hinted n A) → longest m [] h ≤ k → longest m [] h ≤ l → begin n key k m h ≡ begin n key l m h
    same-report m h p q = same m [] _ h p q

  ----------------------------------------------------------------------
  -- 4. A bound for all announcements of the tree bounds the longest one.

  Hints-within : Nat → Hinted n A → Set
  Hints-within b (ret _)        = ⊤
  Hints-within b (choice _ l r) = Hints-within b l × Hints-within b r
  Hints-within b fail           = ⊤
  Hints-within b (under cs h)   = (count-of cs ≤ b) × Hints-within b h

  module _ (b : Nat) (decisions-within : (i : ID) (d : Bool) → count-of (news i d) ≤ b) where

    longest-within  : (m : Nat) (δ : Decisions) (h : Hinted n A) → Hints-within b h → longest m δ h ≤ b
    longest-withinC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (i : ID) (l r : Hinted n A) → Hints-within b l → Hints-within b r → longestC c m δ i l r ≤ b
    longest-within m δ (ret _)        w       = tt
    longest-within m δ (choice i l r) (w , v) = longest-withinC (decided i δ) m δ i l r w v
    longest-within m δ fail           w       = tt
    longest-within m δ (under cs h)   (p , w) = least (count-of cs) (longest m δ h) b p (longest-within m δ h w)
    longest-withinC (just false) m       δ i l r w v = longest-within m δ l w
    longest-withinC (just true)  m       δ i l r w v = longest-within m δ r v
    longest-withinC nothing      zero    δ i l r w v = tt
    longest-withinC nothing      (suc m) δ i l r w v = least (greater (count-of (news i false)) (longest m δ₀ l)) (greater (count-of (news i true)) (longest m δ₁ r)) b
      (least (count-of (news i false)) (longest m δ₀ l) b (decisions-within i false) (longest-within m δ₀ l w))
      (least (count-of (news i true))  (longest m δ₁ r) b (decisions-within i true)  (longest-within m δ₁ r v))
      where
      δ₀ = (i , false) ∷ δ
      δ₁ = (i , true) ∷ δ

------------------------------------------------------------------------
-- 5. The hints of a sum. One says that nothing is left to pay, which takes two constraints, or
-- gives the bits that are needed, at most one for each level of a number that is still read.

quick-limit : Point → Nat
quick-limit P = greater 2 (reach (Point.numbers P) (items (Point.sum P)))

private
  -- A key outside the solver's list gives no constraint.
  atoms-short : (ks : List ID) (bs : List (ID × Bool)) → count-of (atoms ks bs) ≤ count-of bs
  atoms-short ks []             = tt
  atoms-short ks ((i , d) ∷ bs) = by (unknown-of ks i)
    where
    by : (x : Maybe (Unknown (size ks))) → count-of (atom x d (atoms ks bs)) ≤ suc (count-of bs)
    by nothing  = ≤-suc (count-of (atoms ks bs)) (count-of bs) (atoms-short ks bs)
    by (just x) = atoms-short ks bs

  impossible-short : (n : Nat) → count-of (impossible n) ≤ 2
  impossible-short zero    = tt
  impossible-short (suc n) = tt

module _ {Γ : Ctx} (γ : Envᴸ Γ) (ks : List ID) (b : Nat) (two : 2 ≤ b) {A : Set} (T : Tree A) where

  private
    W : Hinted (size ks) A → Set
    W = Hints-within (size ks) (key ks) b

    after-within : (t : Tree A) → W (unhinted γ ks T t)
    after-within (ret _)        = tt
    after-within (choice _ l r) = after-within l , after-within r
    after-within fail           = tt

    end-within : (o : Left) → W (end γ ks T o)
    end-within (just zero)    = after-within T
    end-within (just (suc _)) = tt
    end-within nothing        = tt

  private
    hint-short : (o : Left) (us : List (Item Γ)) → reach γ us ≤ b → count-of (announce ks (bits γ o us)) ≤ b
    hint-short o us p with bits γ o us | bits-short γ o us
    ... | nothing | _ = ≤-trans (count-of (impossible (size ks))) 2 b (impossible-short (size ks)) two
    ... | just bs | q = ≤-trans (count-of (atoms ks bs)) (count-of bs) b (atoms-short ks bs) (≤-trans (count-of bs) (reach γ us) b q p)

  items-within  : (o : Left) (us : List (Item Γ)) → reach γ us ≤ b → W (items-tree γ ks T o us)
  number-within : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → reach γ us ≤ b → W (number-tree γ ks T o a us)
  items-within o []          p = end-within o
  items-within o (unit ∷ us) p = items-within (less-one o) us p
  items-within o (at x ∷ us) p = hint-short o (at x ∷ us) p ,
      number-within o (valueᴸ x γ) us (≤-trans (reach γ us) _ b (≤-plus (height (valueᴸ x γ)) (reach γ us)) p)
  number-within o zeroᴸ           us p = items-within o us p
  number-within o (sucᴸ a)        us p = number-within (less-one o) a us p
  number-within o (choiceᴺ i l r) us p = number-within o l us p , number-within o r us p
  number-within o failᴺ           us p = tt

module _ (ks : List ID) (m t : Nat) (P : Point) where

  hint-tree : Hinted (size ks) (Nat × Nat)
  hint-tree = hinted (Point.sum P) t (Point.numbers P) (Point.after P) ks

  longest-announced : Nat
  longest-announced = longest (size ks) (key ks) m [] hint-tree

module _ (ks : List ID) (once : Once ks) (m t : Nat) (P : Point) where

  private
    b = quick-limit P
    r = reach (Point.numbers P) (items (Point.sum P))

    -- In a list without repetition a decision is told once at most.
    decisions-short : (i : ID) (d : Bool) → count-of (bindings (key ks) i d (vars (size ks))) ≤ b
    decisions-short i d = subst (λ cs → count-of cs ≤ b) (sym (told-lone ks once i d))
      (≤-trans (count-of (atoms ks ((i , d) ∷ []))) 1 b (atoms-short ks ((i , d) ∷ [])) (left-of 1 r b (left-of-two r b (≤-refl b))))
      where
      left-of-two : (r c : Nat) → greater 2 r ≤ c → greater 1 r ≤ c
      left-of-two r c p = least 1 r c (≤-trans 1 2 c tt (left-of 2 r c p)) (right-of 2 r c p)

  -- The limit that is read from the heights is no less than the longest announcement.
  quick-is-enough : longest-announced ks m t P ≤ quick-limit P
  quick-is-enough = longest-within (size ks) (key ks) b decisions-short m [] (hint-tree ks m t P)
    (items-within (Point.numbers P) ks b (left-of 2 r b (≤-refl b)) (observePair (Point.after P)) (just t) (items (Point.sum P)) (right-of 2 r b (≤-refl b)))
