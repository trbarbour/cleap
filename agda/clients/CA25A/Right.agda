{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A: when CA20F's user, with the sum's keys for the solver and all draws as
-- evidence, still knows every status that CA19F's user knows. Three cases are enough: the
-- sum reads no key, both lists begin with the same key, or a check of the solver may look
-- at as many constraints as the longest hint has. Without such a condition it is false
-- (`Controls`). With the first key of all draws in front of the sum's, `Use`, it is true
-- for every budget.
module CA25A.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict; height)
open import Kics.Types
open import Link.Places using (Curried)
open import Link.Read using (Envᴸ; valueᴸ)
open import Meaning.Demand using (Ctx; Var; nat; _⊗_; Exp)
open import CA13H.Language using (Atom; _is_; _≐_; _≢_; Problem) renaming (Var to Unknown)
open import CA13H.Query using (run)
open import CA15E.Assignments using (same-key; key-itself)
open import CA15E.Prune using (Hinted; Known; Report; Skip; Checked; result; Told; not-known; tells; found; walked; skipped; fuel; decisions; check; refuted; open-as; prune; pruneC; enterC; told; erase; opens; at-most; store; owed; known; nothing-known)
  renaming (it-is to told-is)
import CA15E.Prune as Prune
open import CA15E.Sound using (Each; begin; same-answers)
open import CA18B.Numbers using (Bits; needed; turn; when-true; greater)
open import CA18B.Hints renaming (plain to unhinted)
open import CA18B.Justified using (Known-key; Coveredᴺ; covered-value; covered-more; items-justified; justified; erased)
open import CA19F.Program using (Point; keys-of; distinct; keysᴱ)
open import CA19F.Package using (Offer; Route; hints-for; plain; route; tree; report-at)
import CA19F.Package as Landed
import CA19F.Right as F
open import CA20F.Enough using (InItem; support-reads; all-covered; bits-known; KnownBits)
open import CA20F.Judge using (Verdict; it-is; unknown; Why; too-little-fuel; judge; ends; all-end; says)
import CA20F.Judge as J
open import CA20F.Right using (items-front)
import CA20F.Right as T
open import CA20F.Support using (support; read; read-at)
open import CA20F.Use using (Evidence; all-draws; report-with)
import CA20F.Use as Short
open import CA22L.Cost using (Once; distinct-once)
open import CA25A.Twins
open import CA25A.Use

private variable
  Γ Δ : Ctx

------------------------------------------------------------------------
-- 1. How long a hint can be

height : Natᴸ → Nat
height zeroᴸ           = zero
height (sucᴸ a)        = height a
height (choiceᴺ _ l r) = suc (greater (height l) (height r))
height failᴺ           = zero

-- The heights of the numbers in the sum, one for each place where one comes
reach : Envᴸ Γ → List (Item Γ) → Nat
reach γ []          = zero
reach γ (unit ∷ us) = reach γ us
reach γ (at x ∷ us) = height (valueᴸ x γ) + reach γ us

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-left : (a b : Nat) → a ≤ greater a b
  ≤-left zero    b       = tt
  ≤-left (suc a) zero    = ≤-refl a
  ≤-left (suc a) (suc b) = ≤-left a b

  ≤-right : (a b : Nat) → b ≤ greater a b
  ≤-right zero    b       = ≤-refl b
  ≤-right (suc a) zero    = tt
  ≤-right (suc a) (suc b) = ≤-right a b

  ≤-plus : (a b : Nat) → b ≤ (a + b)
  ≤-plus zero    b = ≤-refl b
  ≤-plus (suc a) b = ≤-suc b (a + b) (≤-plus a b)

  ≤-under : (a b c : Nat) → b ≤ c → (a + b) ≤ (a + c)
  ≤-under zero    b c p = p
  ≤-under (suc a) b c p = ≤-under a b c p

  ≤-more : (a b : Nat) → a ≤ (a + b)
  ≤-more zero    b = tt
  ≤-more (suc a) b = ≤-more a b

  Short-by : Nat → Bits → Set
  Short-by n nothing   = ⊤
  Short-by n (just bs) = count-of bs ≤ n

  short-more : (a b : Nat) (bs : Bits) → a ≤ b → Short-by a bs → Short-by b bs
  short-more a b nothing   p h = tt
  short-more a b (just bs) p h = ≤-trans (count-of bs) a b h p

  needed-short : (ok : Nat → Bool) (a : Natᴸ) → Short-by (height a) (needed ok a)
  needed-short ok zeroᴸ = by (ok 0)
    where
    by : (b : Bool) → Short-by zero (when-true b)
    by true  = tt
    by false = tt
  needed-short ok (sucᴸ a) = needed-short (λ v → ok (suc v)) a
  needed-short ok (choiceᴺ i l r) = by (needed ok l) (needed ok r) (needed-short ok l) (needed-short ok r)
    where
    by : (bs cs : Bits) → Short-by (height l) bs → Short-by (height r) cs → Short-by (suc (greater (height l) (height r))) (turn i bs cs)
    by nothing   nothing   p q = tt
    by nothing   (just cs) p q = ≤-trans (count-of cs) (height r) _ q (≤-right (height l) (height r))
    by (just bs) nothing   p q = ≤-trans (count-of bs) (height l) _ p (≤-left (height l) (height r))
    by (just _)  (just _)  p q = tt
  needed-short ok failᴺ = tt

  count-++ : (fs gs : Facts) → count-of (fs ++ gs) ≡ count-of fs + count-of gs
  count-++ []       gs = refl
  count-++ (_ ∷ fs) gs = cong suc (count-++ fs gs)

  ≤-plus-mono : (a b c d : Nat) → a ≤ b → c ≤ d → (a + c) ≤ (b + d)
  ≤-plus-mono zero    b       c d p q = ≤-trans c d (b + d) q (≤-plus b d)
  ≤-plus-mono (suc a) (suc b) c d p q = ≤-plus-mono a b c d p q

module _ (γ : Envᴸ Γ) where

  private
    collect-short : (r : Nat) (us js : List (Item Γ)) → Short-by (reach γ js) (collect γ r us js)
    collect-short r us []          = tt
    collect-short r us (unit ∷ js) = collect-short r us js
    collect-short r us (at x ∷ js) = by (count γ x js) (bits-for γ r us x) (collect γ r us js) (needed-short _ (valueᴸ x γ)) (collect-short r us js)
      where
      a = height (valueᴸ x γ)
      b = reach γ js
      by : (c : Nat) (bs cs : Bits) → Short-by a bs → Short-by b cs → Short-by (a + b) (collect-at γ c bs cs)
      by (suc _) bs        cs        p q = short-more b (a + b) cs (≤-plus a b) q
      by zero    nothing   cs        p q = tt
      by zero    (just bs) nothing   p q = tt
      by zero    (just bs) (just cs) p q = subst (_≤ (a + b)) (sym (count-++ bs cs)) (≤-plus-mono (count-of bs) a (count-of cs) b p q)

  bits-short : (o : Left) (us : List (Item Γ)) → Short-by (reach γ us) (bits γ o us)
  bits-short nothing  us = tt
  bits-short (just r) us = collect-short r us us

------------------------------------------------------------------------
-- 2. The guard with its hints for two lists

module _ (as bs : List ID) (D : Set) (k : Nat) (γ : Envᴸ Γ) where

  open Facts-for as bs
  open Solvers as bs

  private
    yes : Tree ⊤
    yes = ret tt

    Read : List (Item Γ) → Set
    Read us = Each (InItem as γ) us × Each (InItem bs γ) us

    shared : (fs : Facts) → KnownBits as (just fs) → KnownBits bs (just fs) → Shared fs
    shared []       _       _       = tt
    shared (_ ∷ fs) (p , h) (q , g) = (p , q) , shared fs h g

  module _ (stop : Hint D k (impossible (size as)) (impossible (size bs))) where

    items-twin  : (o : Left) (us : List (Item Γ)) → Read us → (D → reach γ us ≤ k) → Twin D k (items-tree γ as yes o us) (items-tree γ bs yes o us)
    number-twin : (o : Left) (a : Natᴸ) (us : List (Item Γ)) → Coveredᴺ as a → Coveredᴺ bs a → Read us → (D → reach γ us ≤ k)
                → Twin D k (number-tree γ as yes o a us) (number-tree γ bs yes o a us)
    items-twin (just zero)    [] h l = tt
    items-twin (just (suc _)) [] h l = tt
    items-twin nothing        [] h l = tt
    items-twin o (unit ∷ us) ((_ , h) , (_ , g)) l = items-twin (less-one o) us (h , g) l
    items-twin o (at x ∷ us) (h , g) l =
      by (bits γ o (at x ∷ us)) (bits-known as γ o (at x ∷ us) h) (bits-known bs γ o (at x ∷ us) g) (bits-short γ o (at x ∷ us)) ,
      number-twin o (valueᴸ x γ) us (fst h) (fst g) (snd h , snd g) λ d → ≤-trans (reach γ us) _ k (≤-plus (height (valueᴸ x γ)) (reach γ us)) (l d)
      where
      by : (b : Bits) → KnownBits as b → KnownBits bs b → Short-by (reach γ (at x ∷ us)) b → Hint D k (announce as b) (announce bs b)
      by nothing   _ _ _ = stop
      by (just fs) p q s = facts fs (shared fs p q) λ d → ≤-trans (count-of fs) _ k s (l d)
    number-twin o zeroᴸ           us c d h l = items-twin o us h l
    number-twin o (sucᴸ a)        us c d h l = number-twin (less-one o) a us c d h l
    number-twin o (choiceᴺ i p q) us (x , c , c′) (y , d , d′) h l = refl , (x , y) , number-twin o p us c d h l , number-twin o q us c′ d′ h l
    number-twin o failᴺ           us c d h l = tt

-- Lists that begin alike
first : List ID → Maybe ID
first []      = nothing
first (i ∷ _) = just i

private
  same-stop : (as bs : List ID) (k : Nat) → first as ≡ first bs → Solvers.Hint as bs ⊥ k (impossible (size as)) (impossible (size bs))
  same-stop []       []       k e = Solvers.facts [] tt λ ()
  same-stop (i ∷ as) (j ∷ bs) k e = subst (λ j → Solvers.Hint (i ∷ as) (j ∷ bs) ⊥ k (impossible (suc (size as))) (impossible (suc (size bs)))) (cong (λ { nothing → i ; (just j) → j }) e)
    (subst (λ c → H (contra c)) (key-itself i) (Solvers.facts fs ((x , y) , (x , y) , tt) λ ()))
    where
    fs : Facts
    fs = (i , true) ∷ (i , false) ∷ []
    x : Known-key (i ∷ as) i
    x = inl tt , refl
    y : Known-key (i ∷ bs) i
    y = inl tt , refl
    H : Problem (suc (size as)) × Problem (suc (size bs)) → Set
    H (cs , ds) = Solvers.Hint (i ∷ as) (i ∷ bs) ⊥ k cs ds
    ends-on : (ks : List ID) → Bool → Problem (suc (size ks))
    ends-on ks c = atom (among i ks c (unknown-of ks i)) true (atom (among i ks c (unknown-of ks i)) false [])
    contra : Bool → Problem (suc (size as)) × Problem (suc (size bs))
    contra c = ends-on as c , ends-on bs c
  same-stop []       (_ ∷ _) k ()
  same-stop (_ ∷ _)  []      k ()

------------------------------------------------------------------------
-- 3. The two searches of a guard

module _ (k m t : Nat) (P : Point) where

  private
    γ  = Point.numbers P
    us = items (Point.sum P)

  Reads : List ID → Set
  Reads ks = Once ks × Each (InItem ks γ) us

  module _ (as bs : List ID) (a : Reads as) (b : Reads bs) where

    private
      alike-with : (D : Set) → (D → 1 ≤ k) → Solvers.Hint as bs D k (impossible (size as)) (impossible (size bs)) → (D → reach γ us ≤ k)
                 → Like (report-with k m as t P) (report-with k m bs t P)
      alike-with D one stop l = twins-search-alike as bs (fst a) (fst b) D k one m
        (hinted (Point.sum P) t γ (Point.after P) as) (hinted (Point.sum P) t γ (Point.after P) bs)
        (items-tree γ as (ret tt) (just t) us) (items-tree γ bs (ret tt) (just t) us)
        (items-front γ as (observePair (Point.after P)) (just t) us) (items-front γ bs (observePair (Point.after P)) (just t) us)
        (items-justified γ as (ret tt) (just t) us) (items-justified γ bs (ret tt) (just t) us)
        (items-twin as bs D k γ stop (just t) us (snd a , snd b) l)
        (trans (erased (Point.sum P) [] t γ (Point.after P) as) (sym (erased (Point.sum P) [] t γ (Point.after P) bs)))

    -- Any budget, if the lists begin with the same key
    alike-by-first : first as ≡ first bs → Like (report-with k m as t P) (report-with k m bs t P)
    alike-by-first e = alike-with ⊥ (λ ()) (same-stop as bs k e) λ ()

    -- Any two lists, if a check looks at a whole hint
    alike-by-budget : 1 ≤ size as → 1 ≤ size bs → 2 ≤ k → reach γ us ≤ k → Like (report-with k m as t P) (report-with k m bs t P)
    alike-by-budget p q two l = alike-with ⊤ (λ _ → ≤-trans 1 2 k tt two) (Solvers.never tt two p q) λ _ → l

  all-read : Reads (keys-of P)
  all-read = distinct-once (keysᴱ (Point.scope P) γ) , each-in us
    where
    each-in : (us : List (Item (Point.scope P))) → Each (InItem (keys-of P) γ) us
    each-in []          = tt
    each-in (unit ∷ us) = tt , each-in us
    each-in (at x ∷ us) = covered-value (keys-of P) γ (all-covered P) x , each-in us

  sum-read : Reads (support P)
  sum-read = distinct-once (read γ us) , support-reads P

------------------------------------------------------------------------
-- 4. What is told rests on the places alone.

forget : Verdict → Told
forget (it-is s)   = told-is s
forget (unknown _) = not-known

private
  enough-at : List ID → List (Nat × Decisions) → Bool
  enough-at js []             = true
  enough-at js ((m , δ) ∷ ps) = at-most (opens (size js) (key js) δ) m && enough-at js ps

  by-places : (js : List ID) {n : Nat} {A : Set} (us : List (Skip n A)) → all-end (just js) us ≡ enough-at js (places us)
  by-places js []       = refl
  by-places js (u ∷ us) = cong (ends (just js) u &&_) (by-places js us)

  own-places : (ks : List ID) (k : Nat) {A : Set} (us : List (Skip (size ks) A)) → Prune.all-ample (size ks) (key ks) k us ≡ enough-at ks (places us)
  own-places ks k []       = refl
  own-places ks k (u ∷ us) = cong (Prune.ample (size ks) (key ks) k u &&_) (own-places ks k us)

  forgotten : (w : Status) (b : Bool) → forget (says {zero} {⊤} w b too-little-fuel) ≡ tells w b
  forgotten cut       b     = refl
  forgotten exhausted true  = refl
  forgotten exhausted false = refl

same-told : (ks : List ID) (k : Nat) {m : Nat} {A : Set} (R : Report (size ks) A) (Q : Report m A) → Like R Q → forget (judge (just ks) Q) ≡ Prune.status-known (size ks) (key ks) k R
same-told ks k R Q (like w p) = trans (forgotten (walked Q) (all-end (just ks) (skipped Q)))
  (trans (cong (λ w → tells w (all-end (just ks) (skipped Q))) (sym w))
         (cong (tells (walked R)) (trans (by-places ks (skipped Q)) (trans (cong (enough-at ks) (sym p)) (sym (own-places ks k (skipped R)))))))

------------------------------------------------------------------------
-- 5. A sum without keys: the solver is told nothing, and nothing is skipped.

private
  -- There is no constraint without unknowns.
  nothing-to-say : (cs : Problem 0) → cs ≡ []
  nothing-to-say []      = refl
  nothing-to-say (c ∷ _) = ⊥-elim (absurd c)
    where
    absurd : Atom 0 → ⊥
    absurd (() is _)
    absurd (() ≐ _)
    absurd (() ≢ _)

  never-refuted : (k : Nat) (s : Known 0) (cs : Problem 0) → check 0 k s cs ≡ refuted → ⊥
  never-refuted k (known σ ds) cs e = open-not-refuted (trans (sym (trans (cong (λ cs → result (run 0 k σ cs)) (nothing-to-say (ds ++ cs))) (idle k))) e)
    where
    open-not-refuted : open-as (known σ []) ≡ refuted → ⊥
    open-not-refuted ()
    idle : (k : Nat) → result (run 0 k σ []) ≡ open-as (known σ [])
    idle zero    = refl
    idle (suc _) = refl

  module _ {A : Set} (at : Unknown 0 → ID) (k : Nat) where

    unskipped  : (m : Nat) (δ : Decisions) (s : Known 0) (h : Hinted 0 A) → skipped (prune 0 at k m δ s h) ≡ []
    unskippedC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known 0) (i : ID) (l r : Hinted 0 A) → skipped (pruneC 0 at k c m δ s i l r) ≡ []
    unskippedE : (c : Checked 0) (m : Nat) (δ : Decisions) (s : Known 0) (cs : Problem 0) (h : Hinted 0 A) → check 0 k s cs ≡ c → skipped (enterC 0 at k c m δ h) ≡ []
    unskipped m δ s (Prune.ret _)        = refl
    unskipped m δ s (Prune.choice i l r) = unskippedC (decided i δ) m δ s i l r
    unskipped m δ s Prune.fail           = refl
    unskipped m δ s (Prune.under cs h)   = unskippedE (check 0 k s cs) m δ s cs h refl
    unskippedC (just false) m       δ s i l r = unskipped m δ s l
    unskippedC (just true)  m       δ s i l r = unskipped m δ s r
    unskippedC nothing      zero    δ s i l r = refl
    unskippedC nothing      (suc m) δ s i l r = both-empty (unskippedE _ m _ s (told 0 at k {A} i false) l refl) (unskippedE _ m _ s (told 0 at k {A} i true) r refl)
      where
      both-empty : {us ws : List (Skip 0 A)} → us ≡ [] → ws ≡ [] → us ++ ws ≡ []
      both-empty p q = trans (cong (_++ _) p) q
    unskippedE refuted     m δ s cs h e = ⊥-elim (never-refuted k s cs e)
    unskippedE (open-as t) m δ s cs h e = unskipped m δ t h

  known-without : (ks : List ID) → ks ≡ [] → {A : Set} (k m : Nat) (h : Hinted (size ks) A) (js : List ID) → Σ Status λ s → judge (just js) (begin (size ks) (key ks) k m h) ≡ it-is s
  known-without []      _  k m h js = walked R , trans (cong (λ us → says {zero} {⊤} (walked R) (all-end (just js) us) too-little-fuel) (unskipped (key []) k m [] (nothing-known 0) h)) (by (walked R))
    where
    R = begin 0 (key []) k m h
    by : (w : Status) → says {zero} {⊤} w true too-little-fuel ≡ it-is w
    by cut       = refl
    by exhausted = refl
  known-without (_ ∷ _) ()

  -- If the one list is empty, no number of the sum has a key.
  no-keys-read : (js : List ID) → js ≡ [] → (γ : Envᴸ Γ) (us : List (Item Γ)) → Each (InItem js γ) us → read γ us ≡ []
  no-keys-read js e γ []          h       = refl
  no-keys-read js e γ (unit ∷ us) (_ , h) = no-keys-read js e γ us h
  no-keys-read js e γ (at x ∷ us) (c , h) = trans (cong (λ rs → read-at γ (count γ x us) (keysᴺ (valueᴸ x γ)) rs) (no-keys-read js e γ us h))
    (trans (cong (λ ks → read-at γ (count γ x us) ks []) (none js e (valueᴸ x γ) c)) (still (count γ x us)))
    where
    none : (js : List ID) → js ≡ [] → (a : Natᴸ) → Coveredᴺ js a → keysᴺ a ≡ []
    none js      e  zeroᴸ           c              = refl
    none js      e  (sucᴸ a)        c              = none js e a c
    none []      e  (choiceᴺ i l r) ((() , _) , _)
    none (_ ∷ _) () (choiceᴺ i l r) c
    none js      e  failᴺ           c              = refl
    still : (c : Nat) → read-at γ c [] [] ≡ []
    still zero    = refl
    still (suc _) = refl

  empty-too : (P : Point) → keys-of P ≡ [] → support P ≡ []
  empty-too P e = cong distinct (no-keys-read (keys-of P) e (Point.numbers P) (items (Point.sum P)) (snd (all-read 0 0 0 P)))

------------------------------------------------------------------------
-- 6. No known status is lost.

data Fair (k : Nat) (P : Point) : Set where
  no-keys    : support P ≡ [] → Fair k P
  same-first : first (keys-of P) ≡ first (support P) → Fair k P
  budget     : 2 ≤ k → reach (Point.numbers P) (items (Point.sum P)) ≤ k → Fair k P

FairR : Nat → Route → Set
FairR k (hints-for _ P) = Fair k P
FairR k plain           = ⊤

private
  status-in : Told → Status
  status-in (told-is s) = s
  status-in not-known   = exhausted

  is-known : (w : Verdict) (s : Status) → forget w ≡ told-is s → w ≡ it-is s
  is-known (it-is _)   s e = cong (λ w → it-is (status-in w)) e
  is-known (unknown _) s ()

  empty? : (ks : List ID) → (ks ≡ []) ⊎ (1 ≤ size ks)
  empty? []      = inl refl
  empty? (_ ∷ _) = inr tt

module _ (k m : Nat) where

  private
    -- The same verdict, but for the reason, which CA19F doesn't give
    same-by : (t : Nat) (P : Point) (ks : List ID) → Like (report-at k m t P) (report-with k m ks t P)
            → forget (judge (just (keys-of P)) (report-with k m ks t P)) ≡ Prune.status-known (size (keys-of P)) (key (keys-of P)) k (report-at k m t P)
    same-by t P ks l = same-told (keys-of P) k (report-at k m t P) (report-with k m ks t P) l

    alike-if : (t : Nat) (P : Point) → Fair k P → (support P ≡ []) ⊎ Like (report-at k m t P) (report-with k m (support P) t P)
    alike-if t P (no-keys e)    = inl e
    alike-if t P (same-first e) = inr (alike-by-first k m t P (keys-of P) (support P) (all-read k m t P) (sum-read k m t P) e)
    alike-if t P (budget two l) = by (empty? (support P)) (empty? (keys-of P))
      where
      by : (support P ≡ []) ⊎ (1 ≤ size (support P)) → (keys-of P ≡ []) ⊎ (1 ≤ size (keys-of P)) → (support P ≡ []) ⊎ Like (report-at k m t P) (report-with k m (support P) t P)
      by (inl e) _       = inl e
      by (inr p) (inl e) = inl (empty-too P e)
      by (inr p) (inr q) = inr (alike-by-budget k m t P (keys-of P) (support P) (all-read k m t P) (sum-read k m t P) q p two l)

  -- For a route: if each search tells the right status, a status that the first one tells is
  -- told by the second.
  keeps : (r : Route) (T : Tree (Nat × Nat)) (o : Outcome (Nat × Nat)) → FairR k r
        → F.Right (snd (Landed.quick k m r T)) o → J.Right (snd (Short.quick k m all-draws r T)) o
        → (s : Status) → snd (Landed.quick k m r T) ≡ told-is s → snd (Short.quick k m all-draws r T) ≡ it-is s
  keeps plain           T o _    _ _ s e = cong (λ w → it-is (status-in w)) e
  keeps (hints-for t P) T o fair h g s e = by (alike-if t P fair)
    where
    new = snd (Short.quick k m all-draws (hints-for t P) T)
    by : (support P ≡ []) ⊎ Like (report-at k m t P) (report-with k m (support P) t P) → new ≡ it-is s
    by (inr l) = is-known new s (trans (same-by t P (support P) l) e)
    by (inl n) = let s′ , p = known-without (support P) n k m (hinted (Point.sum P) t (Point.numbers P) (Point.after P) (support P)) (keys-of P) in
      trans p (cong it-is (trans (subst (λ w → J.Right w o) p g) (sym (subst (λ w → F.Right w o) e h))))

  module _ {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ) where

    never-lost : FairR k (route o s γ) → (w : Status) → snd (Landed.ask-quick k m o s γ) ≡ told-is w → snd (Short.ask-quick k m all-draws o s γ) ≡ it-is w
    never-lost fair = keeps (route o s γ) (tree o s γ) (search m [] (tree o s γ)) fair (F.told-right k m o s γ) (T.verdict-right k m all-draws o s γ)

------------------------------------------------------------------------
-- 7. With the first key of all draws in front, nothing is lost at any budget.

private
  unknown-unless : (b : Bool) (i j : ID) (ks : List ID) → sameID i j ≡ b → unknown-of ks j ≡ nothing → (b ≡ true → ⊥) → unknown-of (i ∷ ks) j ≡ nothing
  unknown-unless true  i j ks e n h = ⊥-elim (h refl)
  unknown-unless false i j ks e n h = cong₂-among e n
    where
    cong₂-among : {b : Bool} {x : Maybe (Unknown (size ks))} → b ≡ false → x ≡ nothing → among i ks b x ≡ nothing
    cong₂-among refl refl = refl

  not-in : (j : ID) (k : ID) (ks : List ID) → unknown-of (k ∷ ks) j ≡ nothing → (sameID k j ≡ false) × (unknown-of ks j ≡ nothing)
  not-in j k ks = by (sameID k j) (unknown-of ks j)
    where
    by : (b : Bool) (x : Maybe (Unknown (size ks))) → among k ks b x ≡ nothing → (b ≡ false) × (x ≡ nothing)
    by true  _        ()
    by false nothing  _ = refl , refl
    by false (just _) ()

  gone : (i : ID) (ks : List ID) → unknown-of (without i ks) i ≡ nothing
  gone i []       = refl
  gone i (j ∷ ks) = by (sameID j i) refl
    where
    by : (b : Bool) → sameID j i ≡ b → unknown-of (unless b j (without i ks)) i ≡ nothing
    by true  e = gone i ks
    by false e = unknown-unless false j i (without i ks) e (gone i ks) λ ()

  still-out : (i j : ID) (ks : List ID) → unknown-of ks j ≡ nothing → unknown-of (without i ks) j ≡ nothing
  still-out i j []       e = refl
  still-out i j (k ∷ ks) e = let p , q = not-in j k ks e in by (sameID k i) p (still-out i j ks q)
    where
    by : (b : Bool) → sameID k j ≡ false → unknown-of (without i ks) j ≡ nothing → unknown-of (unless b k (without i ks)) j ≡ nothing
    by true  p q = q
    by false p q = unknown-unless false k j (without i ks) p q λ ()

  once-without : (i : ID) (ks : List ID) → Once ks → Once (without i ks)
  once-without i []       _       = tt
  once-without i (k ∷ ks) (e , o) = by (sameID k i)
    where
    by : (b : Bool) → Once (unless b k (without i ks))
    by true  = once-without i ks o
    by false = still-out i k ks e , once-without i ks o

  led-once : (as ks : List ID) → Once ks → Once (led-by as ks)
  led-once []      ks o = o
  led-once (i ∷ _) ks o = gone i ks , once-without i ks o

  led-known : (as ks : List ID) (j : ID) → Known-key ks j → Known-key (led-by as ks) j
  led-known []       ks j h = h
  led-known (i ∷ _)  ks j h = in-front ks h
    where
    in-front : (ks : List ID) → Known-key ks j → Known-key (i ∷ without i ks) j
    in-front []       (() , _)
    in-front (k ∷ ks) (inl _ , p) = by (sameID k i) refl
      where
      by : (b : Bool) → sameID k i ≡ b → Known-key (i ∷ unless b k (without i ks)) j
      by true  e = inl tt , trans (sym (same-key k i e)) p
      by false e = inr (inl tt) , p
    in-front (k ∷ ks) (inr x , p) = by (sameID k i) (in-front ks (x , p))
      where
      by : (b : Bool) → Known-key (i ∷ without i ks) j → Known-key (i ∷ unless b k (without i ks)) j
      by true  h           = h
      by false (inl t , p) = inl t , p
      by false (inr y , p) = inr (inr y) , p

  led-first : (as ks : List ID) → (as ≡ [] → ks ≡ []) → first as ≡ first (led-by as ks)
  led-first []      ks h = sym (cong first (h refl))
  led-first (_ ∷ _) ks h = refl

  each-more : (as bs : List ID) → ((j : ID) → Known-key as j → Known-key bs j) → (γ : Envᴸ Γ) (us : List (Item Γ)) → Each (InItem as γ) us → Each (InItem bs γ) us
  each-more as bs f γ []          h       = tt
  each-more as bs f γ (unit ∷ us) (_ , h) = tt , each-more as bs f γ us h
  each-more as bs f γ (at x ∷ us) (c , h) = covered-more as bs f (valueᴸ x γ) c , each-more as bs f γ us h

module _ (k m : Nat) where

  safe-alike : (t : Nat) (P : Point) → Like (report-at k m t P) (safe-report k m t P)
  safe-alike t P = alike-by-first k m t P (keys-of P) (safe-keys P) (all-read k m t P)
    (led-once (keys-of P) (support P) (fst sums) , each-more (support P) (safe-keys P) (led-known (keys-of P) (support P)) (Point.numbers P) (items (Point.sum P)) (snd sums))
    (led-first (keys-of P) (support P) (empty-too P))
    where sums = sum-read k m t P

  private
    paired : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
    paired refl refl = refl

    same-found : (t : Nat) (P : Point) → found (safe-report k m t P) ≡ found (report-at k m t P)
    same-found t P = trans (answers-of (safe-keys P)) (trans (cong (λ T → answers (search m [] T)) (trans (whole (safe-keys P)) (sym (whole (keys-of P))))) (sym (answers-of (keys-of P))))
      where
      g = Point.sum P
      γ = Point.numbers P
      p = Point.after P
      whole : (ks : List ID) → erase (hinted g t γ p ks) ≡ _
      whole ks = erased g [] t γ p ks
      answers-of : (ks : List ID) → found (report-with k m ks t P) ≡ answers (search m [] (erase (hinted g t γ p ks)))
      answers-of ks = same-answers (size ks) (key ks) k m (hinted g t γ p ks) (justified g t γ p ks)

  without-reason : List (Nat × Nat) × Verdict → List (Nat × Nat) × Told
  without-reason q = fst q , forget (snd q)

  -- Answers and verdict are CA19F's.
  safe-same : {e : Exp Δ (nat ⊗ nat)} {f : Supply → Curried Δ Pairᴸ} (o : Offer e f) (s : Supply) (γ : Envᴸ Δ)
            → without-reason (ask-safe k m all-draws o s γ) ≡ Landed.ask-quick k m o s γ
  safe-same o s γ = by (route o s γ)
    where
    by : (r : Route) → without-reason (safe k m all-draws r (tree o s γ)) ≡ Landed.quick k m r (tree o s γ)
    by plain           = refl
    by (hints-for t P) = paired (same-found t P) (same-told (keys-of P) k (report-at k m t P) (safe-report k m t P) (safe-alike t P))
