{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26N, CA24N's records in scope with an allowance for each record. A success whose record
-- was given up is served by the ordinary search, from its own decisions and fuel. A record
-- is finished or given up before the first pair that needs it, so no pair has to be taken back.
module CA26N.Scoped where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import CA13I.Keys using (Agree ; agree-refl ; keys ; known)
open import CA13I.Replay using (Trace ; trace ; traced)
open import CA20L.Priced
open import CA20L.Product using (pair)
open import CA22K.Condition using (trimmed ; walk-ret)
open import CA22K.Tests using (distinct)
open import CA24N.Reach using (size ; kept-part)
open import CA24N.Reuse using (Notes ; noted-down ; note-one ; its-keys ; its-keys-notes ; module Products)
open import CA26N.Building

private variable
  A B C X : Set

private
  lower : (n m : Nat) → suc n ≤ m → n ≤ m
  lower zero    m       p = tt
  lower (suc n) (suc m) p = lower n m p

module Limited {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) where
  open Products {A} {B} f use h using (Fits ; reuse)

  module InScope (allowance : Nat) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where

    record-for : Nat → Decisions → Built X
    record-for n rel = build f allowance n 0 [] (rel ++ δ) u

    serve : Built X → Nat → Decisions → Decisions → A → Outcome C
    serve (fits _ r) n own ε a = select (use own a) n r
    serve full       n own ε a = walk (λ k o b → h k o (a , b)) n own ε u

    -- `own` is the way, `rel` its part on noted keys, `ε` all decisions, `r` the record in scope.
    scoped  : Nat → (own rel ε : Decisions) → Built X → Tree A → Outcome C
    scopedC : Maybe Bool → Nat → (own rel ε : Decisions) → Built X → ID → Tree A → Tree A → Outcome C
    side    : Bool → Nat → ID → Bool → (own rel ε : Decisions) → Built X → Tree A → Outcome C
    scoped n own rel ε r (ret a)         = serve r n own ε a
    scoped n own rel ε r (choice i t t′) = scopedC (decided i ε) n own rel ε r i t t′
    scoped n own rel ε r fail            = outcome [] exhausted
    scopedC (just false) n       own rel ε r i t t′ = scoped n own rel ε r t
    scopedC (just true)  n       own rel ε r i t t′ = scoped n own rel ε r t′
    scopedC nothing      zero    own rel ε r i t t′ = outcome [] cut
    scopedC nothing      (suc n) own rel ε r i t t′ = shareᴸ (relevant i) λ c → join (side c n i false own rel ε r t) (side c n i true own rel ε r t′)
    side true  n i b own rel ε r t = scoped n ((i , b) ∷ own) ((i , b) ∷ rel) ((i , b) ∷ ε) (record-for n ((i , b) ∷ rel)) t
    side false n i b own rel ε r t = scoped n ((i , b) ∷ own) rel ((i , b) ∷ ε) r t

    module _ (fit : Fits) (all : Notes relevant u) where

      -- A record that serves, or the ordinary search
      serve-right : (n n₀ : Nat) (own rel ε : Decisions) (a : A) → n ≤ n₀ → Agree (keys u) (rel ++ δ) ε → serve (record-for n₀ rel) n own ε a ≡ walk h n own ε (pair (ret a) u)
      serve-right n n₀ own rel ε a p e = trans (cong (λ b → serve b n own ε a) (build-right f allowance n₀ 0 [] (rel ++ δ) u)) (by (room-after allowance (rows R)))
        where
        R = gather f n₀ 0 [] (rel ++ δ) u
        by : (m : Maybe Nat) → serve (in-room m R) n own ε a ≡ walk h n own ε (pair (ret a) u)
        by nothing  = walk-ret (a ,_) h n own ε u
        by (just _) = reuse fit u δ ε rel own n n₀ a p e

      scoped-walk  : (n n₀ : Nat) (own rel ε : Decisions) (t : Tree A) → n ≤ n₀ → Agree (keys u) (rel ++ δ) ε → scoped n own rel ε (record-for n₀ rel) t ≡ walk h n own ε (pair t u)
      scoped-walkC : (d : Maybe Bool) (n n₀ : Nat) (own rel ε : Decisions) (i : ID) (t t′ : Tree A) → n ≤ n₀ → Agree (keys u) (rel ++ δ) ε
                   → scopedC d n own rel ε (record-for n₀ rel) i t t′ ≡ walkC h d n own ε i (pair t u) (pair t′ u)
      side-walk    : (c : Bool) (n n₀ : Nat) (i : ID) (b : Bool) (own rel ε : Decisions) (t : Tree A) → n ≤ n₀ → Agree (keys u) (noted-down c i b rel ++ δ) ((i , b) ∷ ε)
                   → side c n i b own rel ε (record-for n₀ rel) t ≡ walk h n ((i , b) ∷ own) ((i , b) ∷ ε) (pair t u)
      scoped-walk n n₀ own rel ε (ret a)         p e = serve-right n n₀ own rel ε a p e
      scoped-walk n n₀ own rel ε (choice i t t′) p e = scoped-walkC (decided i ε) n n₀ own rel ε i t t′ p e
      scoped-walk n n₀ own rel ε fail            p e = refl
      scoped-walkC (just false) n       n₀ own rel ε i t t′ p e = scoped-walk n n₀ own rel ε t p e
      scoped-walkC (just true)  n       n₀ own rel ε i t t′ p e = scoped-walk n n₀ own rel ε t′ p e
      scoped-walkC nothing      zero    n₀ own rel ε i t t′ p e = refl
      scoped-walkC nothing      (suc n) n₀ own rel ε i t t′ p e = joined
        (side-walk (relevant i) n n₀ i false own rel ε t (lower n n₀ p) (note-one u relevant all i false {rel} {δ} e))
        (side-walk (relevant i) n n₀ i true own rel ε t′ (lower n n₀ p) (note-one u relevant all i true {rel} {δ} e))
      side-walk true  n n₀ i b own rel ε t p e = scoped-walk n n ((i , b) ∷ own) ((i , b) ∷ rel) ((i , b) ∷ ε) t (≤-refl n) e
      side-walk false n n₀ i b own rel ε t p e = scoped-walk n n₀ ((i , b) ∷ own) rel ((i , b) ∷ ε) t p e

    ----------------------------------------------------------------------
    -- The entries that are made. A record is made when the first success uses it, once. The
    -- second number says how many successes use the record in scope.

    cost-for : Nat → Decisions → Nat
    cost-for n rel = entries f allowance n 0 [] (rel ++ δ) u

    if-used : Nat → Nat → Nat
    if-used zero    c = 0
    if-used (suc _) c = c

    costs  : Nat → (rel ε : Decisions) → Tree A → Nat × Nat
    costsC : Maybe Bool → Nat → (rel ε : Decisions) → ID → Tree A → Tree A → Nat × Nat
    beyond : Bool → Nat → ID → Bool → (rel ε : Decisions) → Tree A → Nat × Nat
    costs n rel ε (ret a)         = 0 , 1
    costs n rel ε (choice i t t′) = costsC (decided i ε) n rel ε i t t′
    costs n rel ε fail            = 0 , 0
    costsC (just false) n       rel ε i t t′ = costs n rel ε t
    costsC (just true)  n       rel ε i t t′ = costs n rel ε t′
    costsC nothing      zero    rel ε i t t′ = 0 , 0
    costsC nothing      (suc n) rel ε i t t′ = beside-costs (beyond (relevant i) n i false rel ε t) (beyond (relevant i) n i true rel ε t′)
      where
      beside-costs : Nat × Nat → Nat × Nat → Nat × Nat
      beside-costs (c , a) (d , b) = c + d , a + b
    beyond true  n i b rel ε t = closed (costs n ((i , b) ∷ rel) ((i , b) ∷ ε) t)
      where
      closed : Nat × Nat → Nat × Nat
      closed (c , a) = c + if-used a (cost-for n ((i , b) ∷ rel)) , 0
    beyond false n i b rel ε t = costs n rel ((i , b) ∷ ε) t

    whole-cost : Nat → Tree A → Nat
    whole-cost n t = shareᴸ (costs n [] δ t) λ x → fst x + if-used (snd x) (cost-for n [])

  by-scope : Nat → (ID → Bool) → Nat → Decisions → Tree A → Tree B → Outcome C
  by-scope allowance relevant n δ t u = InScope.scoped allowance relevant δ u n [] [] δ (InScope.record-for allowance relevant δ u n []) t

  by-scope-right : Fits → (allowance : Nat) (relevant : ID → Bool) (t : Tree A) (u : Tree B) → Notes relevant u → (n : Nat) (δ : Decisions)
                 → by-scope allowance relevant n δ t u ≡ walk h n [] δ (pair t u)
  by-scope-right fit allowance relevant t u all n δ = InScope.scoped-walk allowance relevant δ u fit all n n [] [] δ t (≤-refl n) (agree-refl (keys u) δ)

  -- The one to use. It reads the part of the second tree that the fuel reaches, as CA24N's does.
  in-scope : Nat → Nat → Decisions → Tree A → Tree B → Outcome C
  in-scope allowance n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → by-scope allowance (λ i → known i ks) n δ t v

  in-scope-right : Fits → (allowance : Nat) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) → in-scope allowance n δ t u ≡ walk h n [] δ (pair t u)
  in-scope-right fit allowance t u n δ = trans (by-scope-right fit allowance (its-keys v) t v (its-keys-notes v) n δ) (kept-part h n δ u t)
    where v = trimmed n δ u

  -- What it costs in entries
  in-scope-cost : Nat → Nat → Decisions → Tree A → Tree B → Nat
  in-scope-cost allowance n δ t u = shareᴸ (trimmed n δ u) λ v → shareᴸ (distinct v) λ ks → InScope.whole-cost allowance (λ i → known i ks) δ v n t

------------------------------------------------------------------------
-- All entries of all records are at most the allowance for each success of the first tree.

times : Nat → Nat → Nat
times zero    l = 0
times (suc s) l = l + times s l

successes : Nat → Decisions → Tree A → Nat
successes n ε t = size (answers (search n ε t))

private
  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  ≤-plus zero    zero    c d p q = q
  ≤-plus zero    (suc b) c d p q = up c (b + d) (≤-plus zero b c d tt q)
    where
    up : (a b : Nat) → a ≤ b → a ≤ suc b
    up zero    b       p = tt
    up (suc a) (suc b) p = up a b p
  ≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm a zero    = zero-right a
    where
    zero-right : (a : Nat) → a + 0 ≡ a
    zero-right zero    = refl
    zero-right (suc a) = cong suc (zero-right a)
  +-comm a (suc b) = trans (suc-right a b) (cong suc (+-comm a b))
    where
    suc-right : (a b : Nat) → a + suc b ≡ suc (a + b)
    suc-right zero    b = refl
    suc-right (suc a) b = cong suc (suc-right a b)

  crossed : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  crossed a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_) (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

  times-+ : (a b l : Nat) → times (a + b) l ≡ times a l + times b l
  times-+ zero    b l = refl
  times-+ (suc a) b l = trans (cong (l +_) (times-+ a b l)) (sym (+-assoc l (times a l) (times b l)))

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

module _ {A B X C : Set} (f : Decisions → B → X) (use : Decisions → A → Nat → X → C) (h : Worker (A × B) C) (l : Nat) (relevant : ID → Bool) (δ : Decisions) (u : Tree B) where
  open Limited.InScope {A} {B} f use h l relevant δ u

  private
    used-once : (a b : Nat) → if-used (a + b) l ≤ if-used a l + if-used b l
    used-once zero    b = ≤-refl (if-used b l)
    used-once (suc a) b = subst (_≤ l + if-used b l) (+-comm l 0) (≤-plus l l 0 (if-used b l) (≤-refl l) tt)

    Within : Nat × Nat → Nat → Set
    Within (c , a) s = c + if-used a l ≤ times s l

    within  : (n : Nat) (rel ε : Decisions) (t : Tree A) → Within (costs n rel ε t) (successes n ε t)
    withinC : (d : Maybe Bool) (n : Nat) (rel ε : Decisions) (i : ID) (t t′ : Tree A) → Within (costsC d n rel ε i t t′) (size (answers (searchC d n ε i t t′)))
    beyond-within : (c : Bool) (n : Nat) (i : ID) (b : Bool) (rel ε : Decisions) (t : Tree A) → Within (beyond c n i b rel ε t) (successes n ((i , b) ∷ ε) t)
    within n rel ε (ret a)         = subst (l ≤_) (sym (+-comm l 0)) (≤-refl l)
    within n rel ε (choice i t t′) = withinC (decided i ε) n rel ε i t t′
    within n rel ε fail            = tt
    withinC (just false) n       rel ε i t t′ = within n rel ε t
    withinC (just true)  n       rel ε i t t′ = within n rel ε t′
    withinC nothing      zero    rel ε i t t′ = tt
    withinC nothing      (suc n) rel ε i t t′ = by (beyond (relevant i) n i false rel ε t) (beyond (relevant i) n i true rel ε t′)
        (beyond-within (relevant i) n i false rel ε t) (beyond-within (relevant i) n i true rel ε t′)
      where
      xs = answers (search n ((i , false) ∷ ε) t)
      ys = answers (search n ((i , true) ∷ ε) t′)
      by : (x y : Nat × Nat) → Within x (size xs) → Within y (size ys) → Within (fst x + fst y , snd x + snd y) (size (xs ++ ys))
      by (c , a) (d , b) p q = ≤-trans ((c + d) + if-used (a + b) l) ((c + if-used a l) + (d + if-used b l)) (times (size (xs ++ ys)) l)
        (subst (((c + d) + if-used (a + b) l) ≤_) (crossed c d (if-used a l) (if-used b l)) (≤-plus (c + d) (c + d) _ _ (≤-refl (c + d)) (used-once a b)))
        (subst (((c + if-used a l) + (d + if-used b l)) ≤_) (sym (trans (cong (λ s → times s l) (size-++ xs ys)) (times-+ (size xs) (size ys) l))) (≤-plus (c + if-used a l) (times (size xs) l) (d + if-used b l) (times (size ys) l) p q))
    beyond-within true  n i b rel ε t = by (costs n ((i , b) ∷ rel) ((i , b) ∷ ε) t) (within n ((i , b) ∷ rel) ((i , b) ∷ ε) t)
      where
      e = cost-for n ((i , b) ∷ rel)
      within-room : (a : Nat) → if-used a e ≤ if-used a l
      within-room zero    = tt
      within-room (suc _) = entries-bounded f l n 0 [] (((i , b) ∷ rel) ++ δ) u
      by : (x : Nat × Nat) → Within x (successes n ((i , b) ∷ ε) t) → Within (fst x + if-used (snd x) e , 0) (successes n ((i , b) ∷ ε) t)
      by (c , a) p = subst (_≤ times (successes n ((i , b) ∷ ε) t) l) (sym (+-comm (c + if-used a e) 0)) (≤-trans (c + if-used a e) (c + if-used a l) (times (successes n ((i , b) ∷ ε) t) l) (≤-plus c c _ _ (≤-refl c) (within-room a)) p)
    beyond-within false n i b rel ε t = within n rel ((i , b) ∷ ε) t

  cost-bounded : (n : Nat) (t : Tree A) → whole-cost n t ≤ times (successes n δ t) l
  cost-bounded n t = by (costs n [] δ t) (within n [] δ t)
    where
    first-room : (a : Nat) → if-used a (cost-for n []) ≤ if-used a l
    first-room zero    = tt
    first-room (suc _) = entries-bounded f l n 0 [] δ u
    by : (x : Nat × Nat) → Within x (successes n δ t) → fst x + if-used (snd x) (cost-for n []) ≤ times (successes n δ t) l
    by (c , a) p = ≤-trans (c + if-used a (cost-for n [])) (c + if-used a l) _ (≤-plus c c _ _ (≤-refl c) (first-room a)) p

------------------------------------------------------------------------
-- Pairs, and pairs with their decisions and spare fuel, for all trees, allowances, fuel and
-- decisions of the caller

module Limited-pairs {A B : Set} = Limited {A} {B} (λ _ b → b) (λ _ a _ b → a , b) values
module Limited-traces {A B : Set} = Limited {A} {B} (λ own b → own , b) (λ own₁ a m x → trace (a , snd x) (fst x ++ own₁) m) traces

module _ (allowance : Nat) (t : Tree A) (u : Tree B) (n : Nat) (δ : Decisions) where

  limited-search : Limited-pairs.in-scope allowance n δ t u ≡ search n δ (pair t u)
  limited-search = trans (Limited-pairs.in-scope-right (λ _ _ _ _ _ → refl) allowance t u n δ) (walk-search n [] δ (pair t u))

  limited-traced : Limited-traces.in-scope allowance n δ t u ≡ traced n δ (pair t u)
  limited-traced = trans (Limited-traces.in-scope-right (λ _ _ _ _ _ → refl) allowance t u n δ) (walk-traced n δ (pair t u))

  in-scope-bounded : Limited-pairs.in-scope-cost allowance n δ t u ≤ times (successes n δ t) allowance
  in-scope-bounded = cost-bounded (λ _ b → b) (λ _ a _ b → a , b) values allowance (its-keys v) δ v n t
    where v = trimmed n δ u
