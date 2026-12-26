{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25A: two solvers side by side. They run on one guard with two lists of keys, `as`
-- and `bs`. Each list has the keys that the guard reads, and each key once. What the two
-- are told is then the same, but for one thing. Where a guard can't hold any more, the
-- hint is a contradiction about the FIRST key of the list, and the lists may begin with
-- different keys. `Hint` says when that does no harm.
--
-- `Drained` is a promise about the budget: a check looks at everything that it is told of.
-- It may be `⊥`, for any budget.
module CA25A.Twins where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run)
open import CA13H.Language renaming (Var to Unknown)
import CA13H.Store
open import CA13H.Store using (Store; start; start-all; tell; In; Exact; tell-exact; tell-finds)
open import CA13H.Query using (run; run-rest)
open import CA15E.Assignments using (Assignment; Agrees; Follows; follow; same-key; key-itself; agrees-less; agrees-newest)
open import CA15E.Prune
open import CA15E.Sound using (Each; each-++; begin; row; Justified; Implied; Learnt; check-keeps; bindings-hold; refuted-barren)
open import CA18B.Hints using (size; key; unknown-of; among; atom; atoms; impossible)
open import CA18B.Justified using (Known-key; unknown-right; atoms-hold)
open import CA20F.Behind using (Bare; Front)
open import CA20F.Enough using (finds)
open import CA22L.Cost using (Once)

------------------------------------------------------------------------
-- 1. What a decision tells is one constraint, if each key is listed once.

private
  older : {n : Nat} → List (Unknown n) → List (Unknown (suc n))
  older []       = []
  older (x ∷ xs) = inr x ∷ older xs

  rest : {n : Nat} → List (Unknown n) → List (Unknown n)
  rest []       = []
  rest (_ ∷ xs) = xs

  -- `vars` has a local function without a name. `with` brings it to where it can be read.
  mutual
    olders : (n : Nat) (xs : List (Unknown n)) → _ ≡ older xs
    olders n []       = refl
    olders n (x ∷ xs) = cong (inr x ∷_) (olders n xs)

    older-rest : (n : Nat) → rest (vars (suc n)) ≡ older (vars n)
    older-rest n with vars n
    ... | xs = olders n xs

  older-vars : (n : Nat) → vars (suc n) ≡ inl tt ∷ older (vars n)
  older-vars n = cong (inl tt ∷_) (older-rest n)

  -- One constraint, or none
  lone : {n : Nat} → Maybe (Unknown n) → Bool → Problem n
  lone m b = atom m b []

told-lone : (ks : List ID) → Once ks → (i : ID) (b : Bool) → bindings (key ks) i b (vars (size ks)) ≡ atoms ks ((i , b) ∷ [])
told-lone []       _          i b = refl
told-lone (j ∷ ks) (no , once) i b = trans (cong (bindings (key (j ∷ ks)) i b) (older-vars (size ks))) (by (sameID j i) refl)
  where
  up : Problem (size ks) → Problem (suc (size ks))
  up []              = []
  up ((x is c) ∷ cs) = inr x is c ∷ up cs
  up (_ ∷ cs)        = up cs
  moved : (xs : List (Unknown (size ks))) → bindings (key (j ∷ ks)) i b (older xs) ≡ up (bindings (key ks) i b xs)
  moved []       = refl
  moved (x ∷ xs) = on (sameID (key ks x) i) (moved xs)
    where
    on : (c : Bool) {cs : Problem (suc (size ks))} {ds : Problem (size ks)} → cs ≡ up ds → add c (inr x is b) cs ≡ up (add c (x is b) ds)
    on true  e = cong (inr x is b ∷_) e
    on false e = e
  the-rest : bindings (key (j ∷ ks)) i b (older (vars (size ks))) ≡ up (lone (unknown-of ks i) b)
  the-rest = trans (moved (vars (size ks))) (cong up (told-lone ks once i b))
  by : (c : Bool) → sameID j i ≡ c → add c (inl tt is b) (bindings (key (j ∷ ks)) i b (older (vars (size ks)))) ≡ lone (among j ks c (unknown-of ks i)) b
  by true  e = cong (inl tt is b ∷_) (trans the-rest (cong (λ m → up (lone m b)) (subst (λ i → unknown-of ks i ≡ nothing) (same-key j i e) no)))
  by false e = trans the-rest (on (unknown-of ks i))
    where
    on : (m : Maybe (Unknown (size ks))) → up (lone m b) ≡ lone (among j ks false m) b
    on nothing  = refl
    on (just _) = refl

------------------------------------------------------------------------
-- 2. Facts. Both lists have the key of each, so both solvers are told of it.

Facts : Set
Facts = List (ID × Bool)

count-of : {B : Set} → List B → Nat
count-of []       = zero
count-of (_ ∷ xs) = suc (count-of xs)

atoms-++ : (ks : List ID) (fs gs : Facts) → atoms ks (fs ++ gs) ≡ atoms ks fs ++ atoms ks gs
atoms-++ ks []             gs = refl
atoms-++ ks ((i , b) ∷ fs) gs = by (unknown-of ks i) (atoms-++ ks fs gs)
  where
  by : (m : Maybe (Unknown (size ks))) {cs ds : Problem (size ks)} → cs ≡ ds ++ atoms ks gs → atom m b cs ≡ atom m b ds ++ atoms ks gs
  by nothing  e = e
  by (just x) e = cong (x is b ∷_) e

atom-found : (ks : List ID) (i : ID) (b : Bool) (fs : Facts) {x : Unknown (size ks)} → unknown-of ks i ≡ just x → atoms ks ((i , b) ∷ fs) ≡ x is b ∷ atoms ks fs
atom-found ks i b fs e = cong (λ m → atom m b (atoms ks fs)) e

-- The store knows these facts and no more.
Stands : (ks : List ID) → Facts → Store (size ks) → Set
Stands ks fs σ = (ρ : Val (size ks)) → In (size ks) ρ σ ⇔ All (size ks) ρ (atoms ks fs)

private
  -- What a valuation gives a key, and `false` outside the list
  bit-of : (n : Nat) → Val n → Maybe (Unknown n) → Bool
  bit-of n ρ nothing  = false
  bit-of n ρ (just x) = look n ρ x

  gives : (ks : List ID) → Val (size ks) → Assignment
  gives ks ρ i = bit-of (size ks) ρ (unknown-of ks i)

  gives-it : (ks : List ID) (ρ : Val (size ks)) (i : ID) {x : Unknown (size ks)} → unknown-of ks i ≡ just x → gives ks ρ i ≡ look (size ks) ρ x
  gives-it ks ρ i e = cong (bit-of (size ks) ρ) e

module Facts-for (as bs : List ID) where

  Both : ID → Set
  Both i = Known-key as i × Known-key bs i

  Shared : Facts → Set
  Shared = Each λ f → Both (fst f)

  -- A valuation for the one list gives one for the other.
  over : (fs : Facts) → Shared fs → (ρ : Val (size as)) → All (size as) ρ (atoms as fs) → Σ (Val (size bs)) λ τ → All (size bs) τ (atoms bs fs)
  over fs h ρ a = row {⊤} (size bs) (key bs) (gives as ρ) , atoms-hold {⊤} bs (gives as ρ) fs (each fs h a)
    where
    each : (fs : Facts) → Shared fs → All (size as) ρ (atoms as fs) → Each (λ f → gives as ρ (fst f) ≡ snd f) fs
    each []             _              a = tt
    each ((i , b) ∷ fs) ((k , _) , h) a = let x , e = finds as i k ; p , r = subst (All (size as) ρ) (atom-found as i b fs e) a in
      trans (gives-it as ρ i e) p , each fs h r

module Solvers (as bs : List ID) where

  open Facts-for as bs
  private
    module Back = Facts-for bs as
    n = size as
    m = size bs

    turned : (fs : Facts) → Shared fs → Back.Shared fs
    turned []       _             = tt
    turned (_ ∷ fs) ((k , l) , h) = (l , k) , turned fs h

  -- The two solvers know the same and owe the same.
  record Alike (gs fs : Facts) (s : Known n) (t : Known m) : Set where
    constructor alike
    field
      left-knows  : Stands as gs (store s)
      right-knows : Stands bs gs (store t)
      left-owes   : owed s ≡ atoms as fs
      right-owes  : owed t ≡ atoms bs fs
      told-both   : Shared gs
      owed-both   : Shared fs

  data Agree (P : Facts → Set) : Checked n → Checked m → Set where
    both-refuted : Agree P refuted refuted
    both-open    : {gs fs : Facts} {s : Known n} {t : Known m} → Alike gs fs s t → P fs → Agree P (open-as s) (open-as t)

  private
    stands-more : (ks : List ID) (gs : Facts) (σ : Store (size ks)) (i : ID) (b : Bool) {x : Unknown (size ks)} → unknown-of ks i ≡ just x → Stands ks gs σ
                → (ρ : Val (size ks)) → (In (size ks) ρ σ × (look (size ks) ρ x ≡ b)) ⇔ All (size ks) ρ (atoms ks ((i , b) ∷ gs))
    stands-more ks gs σ i b e h ρ = (λ { (m , p) → subst (All (size ks) ρ) (sym (atom-found ks i b gs e)) (p , fst (h ρ) m) })
      , λ a → let p , r = subst (All (size ks) ρ) (atom-found ks i b gs e) a in snd (h ρ) r , p

    same-run : (P : Facts → Set) (k : Nat) (gs fs : Facts) (σ : Store n) (τ : Store m) → Stands as gs σ → Stands bs gs τ → Shared gs → Shared fs
             → ((fs′ : Facts) → (count-of fs ≤ k → fs′ ≡ []) → P fs′)
             → Agree P (result (run n k σ (atoms as fs))) (result (run m k τ (atoms bs fs)))
    same-run P k gs [] σ τ p q g f l = both-open {gs = gs} {fs = []} (alike p q refl refl g tt) (l [] λ _ → refl)
    same-run P zero gs fs@((i , b) ∷ fs′) σ τ p q g f l =
      subst (λ cs → Agree P (result (run n zero σ cs)) (result (run m zero τ (atoms bs fs)))) (sym ea)
        (subst (λ cs → Agree P (open-as (known σ (x is b ∷ atoms as fs′))) (result (run m zero τ cs))) (sym eb)
          (both-open (alike p q (sym ea) (sym eb) g f) (l fs λ ())))
      where
      x = fst (finds as i (fst (fst f)))
      y = fst (finds bs i (snd (fst f)))
      ea = atom-found as i b fs′ (snd (finds as i (fst (fst f))))
      eb = atom-found bs i b fs′ (snd (finds bs i (snd (fst f))))
    same-run P (suc k) gs fs@((i , b) ∷ fs′) σ τ p q g f l =
      subst (λ cs → Agree P (result (run n (suc k) σ cs)) (result (run m (suc k) τ (atoms bs fs)))) (sym ea)
        (subst (λ cs → Agree P (result (run-rest n k (tell n σ (x is b)) (atoms as fs′))) (result (run m (suc k) τ cs))) (sym eb)
          (by (tell n σ (x is b)) (tell m τ (y is b)) (tell-exact n σ (x is b)) (tell-exact m τ (y is b))))
      where
      fa = finds as i (fst (fst f))
      fb = finds bs i (snd (fst f))
      x = fst fa
      y = fst fb
      ea = atom-found as i b fs′ (snd fa)
      eb = atom-found bs i b fs′ (snd fb)
      gs′ = (i , b) ∷ gs
      shared : Shared gs′
      shared = fst f , g
      by : (r : Maybe (Store n)) (r′ : Maybe (Store m)) → Exact n r (λ ρ → In n ρ σ × Sat n ρ (x is b)) → Exact m r′ (λ ρ → In m ρ τ × Sat m ρ (y is b))
         → Agree P (result (run-rest n k r (atoms as fs′))) (result (run-rest m k r′ (atoms bs fs′)))
      by nothing   nothing   e e′ = both-refuted
      by (just σ′) (just τ′) e e′ = same-run P k gs′ fs′ σ′ τ′
        (λ ρ → (λ i → fst (stands-more as gs σ _ b (snd fa) p ρ) (fst (e ρ) i)) , λ a → snd (e ρ) (snd (stands-more as gs σ _ b (snd fa) p ρ) a))
        (λ ρ → (λ i → fst (stands-more bs gs τ _ b (snd fb) q ρ) (fst (e′ ρ) i)) , λ a → snd (e′ ρ) (snd (stands-more bs gs τ _ b (snd fb) q ρ) a))
        shared (snd f) l
      by nothing   (just τ′) e e′ = let ρ , a = Back.over gs′ (turned gs′ shared) (CA13H.Store.model m τ′)
                                                  (fst (stands-more bs gs τ i b (snd fb) q _) (fst (e′ _) (CA13H.Store.model-in m τ′))) in
        ⊥-elim (e ρ (snd (stands-more as gs σ i b (snd fa) p ρ) a))
      by (just σ′) nothing   e e′ = let ρ , a = over gs′ shared (CA13H.Store.model n σ′)
                                                  (fst (stands-more as gs σ i b (snd fa) p _) (fst (e _) (CA13H.Store.model-in n σ′))) in
        ⊥-elim (e′ ρ (snd (stands-more bs gs τ i b (snd fb) q ρ) a))

  -- One check, told of the same new facts
  same-check : (P : Facts → Set) (k : Nat) {gs fs : Facts} {s : Known n} {t : Known m} → Alike gs fs s t → (new : Facts) → Shared new
             → ((fs′ : Facts) → (count-of (fs ++ new) ≤ k → fs′ ≡ []) → P fs′) → Agree P (check n k s (atoms as new)) (check m k t (atoms bs new))
  same-check P k {gs} {fs} {s} {t} (alike p q oa ob g f) new h l =
    subst (λ cs → Agree P (result (run n k (store s) cs)) (check m k t (atoms bs new))) (sym (trans (cong (_++ atoms as new) oa) (sym (atoms-++ as fs new))))
      (subst (λ cs → Agree P (result (run n k (store s) (atoms as (fs ++ new)))) (result (run m k (store t) cs))) (sym (trans (cong (_++ atoms bs new) ob) (sym (atoms-++ bs fs new))))
        (same-run P k gs (fs ++ new) (store s) (store t) p q g (each-++ fs f h) l))

------------------------------------------------------------------------
-- 3. Two trees with hints for the two lists

  -- A hint as facts, or the contradiction, about whichever key. If the two are about
  -- different keys, one of the solvers may see the contradiction earlier. It doesn't if a
  -- check looks at everything.
  data Hint (Drained : Set) (k : Nat) : Problem n → Problem m → Set where
    facts : (fs : Facts) → Shared fs → (Drained → count-of fs ≤ k) → Hint Drained k (atoms as fs) (atoms bs fs)
    never : Drained → 2 ≤ k → 1 ≤ n → 1 ≤ m → Hint Drained k (impossible n) (impossible m)

  Twin : (Drained : Set) (k : Nat) → Hinted n ⊤ → Hinted m ⊤ → Set
  Twin D k (ret _)        (ret _)          = ⊤
  Twin D k (choice i l r) (choice j l′ r′) = (i ≡ j) × (Both i × (Twin D k l l′ × Twin D k r r′))
  Twin D k fail           fail             = ⊤
  Twin D k (under cs g)   (under ds h)     = Hint D k cs ds × Twin D k g h
  Twin D k _              _                = ⊥

-- Where the search skipped, whatever is there
places : {n : Nat} {A : Set} → List (Skip n A) → List (Nat × Decisions)
places []       = []
places (u ∷ us) = (fuel u , decisions u) ∷ places us

private
  places-++ : {n : Nat} {A : Set} (us ws : List (Skip n A)) → places (us ++ ws) ≡ places us ++ places ws
  places-++ []       ws = refl
  places-++ (u ∷ us) ws = cong (_ ∷_) (places-++ us ws)

  two : {B C D : Set} (f : B → C → D) {x x′ : B} {y y′ : C} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
  two f refl refl = refl

  -- A contradiction, told to a solver that owes nothing
  seen : (n k : Nat) (σ : Store n) → 2 ≤ k → 1 ≤ n → check n k (known σ []) (impossible n) ≡ refuted
  seen (suc n) (suc (suc k)) σ _ _ = by (tell (suc n) σ (inl tt is true)) (tell-exact (suc n) σ (inl tt is true))
    where
    not-both : {b : Bool} → b ≡ true → b ≡ false → ⊥
    not-both refl ()
    by : (r : Maybe (Store (suc n))) → Exact (suc n) r (λ ρ → In (suc n) ρ σ × (look (suc n) ρ (inl tt) ≡ true))
       → result (run-rest (suc n) (suc k) r (inl tt is false ∷ [])) ≡ refuted
    by nothing  e = refl
    by (just τ) e = cong (λ r → result (run-rest (suc n) k r [])) (tell-finds (suc n) τ (inl tt is false) λ ρ i s → not-both (snd (fst (e ρ) i)) s)
  seen (suc n) zero          σ () _
  seen (suc n) (suc zero)    σ () _
  seen zero    k             σ _  ()

------------------------------------------------------------------------
-- 4. Behind the guard nothing is refuted, so the search there is the ordinary one.

module _ {A : Set} (n : Nat) (at : Unknown n → ID) (k : Nat) where

  private
    T = told n at k {⊤}

  Imp : Decisions → Known n → Problem n → Hinted n ⊤ → Set
  Imp = Implied {⊤} n at

  branch : (δ : Decisions) (s : Known n) (i : ID) (d : Bool) (g c : Hinted n ⊤) → decided i δ ≡ nothing
         → ((e : Assignment) (v : ⊤) → e i ≡ d → Follows e (erase c) v → Follows e (erase g) v)
         → Imp δ s [] g → Imp ((i , d) ∷ δ) s (T i d) c
  branch δ s i d g c o into imp e v a f = let p = agrees-newest i d δ e a in
    fst (imp e v (agrees-less i d δ e o a) (into e v p f)) , bindings-hold {⊤} n at e i d p (vars n)

  checked : (δ : Decisions) (s t : Known n) (cs : Problem n) (g : Hinted n ⊤) → check n k s cs ≡ open-as t → Imp δ s cs g → Imp δ t [] g
  checked δ s t cs g r imp e v a f = let hs , c = imp e v a f in subst (Learnt {⊤} n at e) r (check-keeps {⊤} n at k s cs e hs c) , tt

  -- The search of a tree without hints, and nothing skipped
  record Plain (R : Report n A) (o : Outcome A) : Set where
    constructor as-it-is
    field
      status-is   : walked R ≡ status o
      no-skips    : skipped R ≡ []
  open Plain public

  private
    done : Hinted n ⊤
    done = ret tt

  behind  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Bare h → Imp δ s [] done → Plain (prune n at k m δ s h) (search m δ (erase h))
  behindC : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → decided i δ ≡ c → Bare l → Bare r → Imp δ s [] done
          → Plain (pruneC n at k c m δ s i l r) (searchC c m δ i (erase l) (erase r))
  behindE : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → check n k s cs ≡ c → Bare h → Imp δ s cs done
          → Plain (enterC n at k c m δ h) (search m δ (erase h))
  behind m δ s (ret _)        _         imp = as-it-is refl refl
  behind m δ s (choice i l r) (bl , br) imp = let as-it-is p q = behindC (decided i δ) m δ s i l r refl bl br imp in as-it-is p q
  behind m δ s fail           _         imp = as-it-is refl refl
  behindC (just false) m       δ s i l r o bl br imp = behind m δ s l bl imp
  behindC (just true)  m       δ s i l r o bl br imp = behind m δ s r br imp
  behindC nothing      zero    δ s i l r o bl br imp = as-it-is refl refl
  behindC nothing      (suc m) δ s i l r o bl br imp =
    let as-it-is p q   = behindE _ m _ s (T i false) l refl bl (branch δ s i false done done o (λ _ _ _ f → f) imp)
        as-it-is p′ q′ = behindE _ m _ s (T i true)  r refl br (branch δ s i true  done done o (λ _ _ _ f → f) imp)
    in as-it-is (two both p p′) (two _++_ q q′)
  behindE refuted     m δ s cs h r _  imp = ⊥-elim (refuted-barren {⊤} n at k δ s cs done imp r {tt} refl)
  behindE (open-as t) m δ s cs h r bh imp = behind m δ t h bh (checked δ s t cs done r imp)

------------------------------------------------------------------------
-- 5. The two searches skip at the same places, and their walked parts end alike.

record Like {n m : Nat} {A : Set} (R : Report n A) (Q : Report m A) : Set where
  constructor like
  field
    walked-same : walked R ≡ walked Q
    places-same : places (skipped R) ≡ places (skipped Q)
open Like public

private
  lefts rights : {A : Set} → Tree A → Tree A
  lefts (choice _ l _)  = l
  lefts _               = fail
  rights (choice _ _ r) = r
  rights _              = fail

module _ (as bs : List ID) (once-a : Once as) (once-b : Once bs) (D : Set) (k : Nat) (one : D → 1 ≤ k) {A : Set} where

  open Facts-for as bs
  open Solvers as bs

  private
    n = size as
    m = size bs
    PA = prune  n (key as) k {A}
    PB = prune  m (key bs) k {A}
    CA = pruneC n (key as) k {A}
    CB = pruneC m (key bs) k {A}
    EA = enterC n (key as) k {A}
    EB = enterC m (key bs) k {A}
    IA = Imp {A} n (key as) k
    IB = Imp {A} m (key bs) k
    JA = Justified {⊤} n (key as)
    JB = Justified {⊤} m (key bs)

    Nothing-owed : Facts → Set
    Nothing-owed fs = D → fs ≡ []

    record State (s : Known n) (t : Known m) : Set where
      constructor state
      field
        {gs fs} : Facts
        same    : Alike gs fs s t
        drained : Nothing-owed fs

    after-facts : {s : Known n} {t : Known m} → State s t → (new : Facts) → Shared new → (D → count-of new ≤ k)
                → Agree Nothing-owed (check n k s (atoms as new)) (check m k t (atoms bs new))
    after-facts (state {fs = fs} a e) new h small = same-check Nothing-owed k a new h λ fs′ l d → l (subst (λ fs → count-of (fs ++ new) ≤ k) (sym (e d)) (small d))

    after-hint : {s : Known n} {t : Known m} {cs : Problem n} {ds : Problem m} → State s t → Hint D k cs ds → Agree Nothing-owed (check n k s cs) (check m k t ds)
    after-hint S (facts fs h small) = after-facts S fs h small
    after-hint {s} {t} (state (alike _ _ oa ob _ _) e) (never d two na nb) =
      subst (λ c → Agree Nothing-owed c (check m k t (impossible m))) (sym (at-once n s (trans oa (cong (atoms as) (e d))) na))
        (subst (Agree Nothing-owed refuted) (sym (at-once m t (trans ob (cong (atoms bs) (e d))) nb)) both-refuted)
      where
      at-once : (n : Nat) (s : Known n) → owed s ≡ [] → 1 ≤ n → check n k s (impossible n) ≡ refuted
      at-once n (known σ _) refl one = seen n k σ two one

    after-choice : {s : Known n} {t : Known m} → State s t → (i : ID) (d : Bool) → Both i
                 → Agree Nothing-owed (check n k s (told n (key as) k {A} i d)) (check m k t (told m (key bs) k {A} i d))
    after-choice {s} {t} S i d both-know = subst (λ cs → Agree Nothing-owed (check n k s cs) (check m k t (told m (key bs) k {A} i d))) (sym (told-lone as once-a i d))
      (subst (λ ds → Agree Nothing-owed (check n k s (atoms as ((i , d) ∷ []))) (check m k t ds)) (sym (told-lone bs once-b i d))
        (after-facts S ((i , d) ∷ []) (both-know , tt) one))

    joined : {R R′ : Report n A} {Q Q′ : Report m A} → Like R Q → Like R′ Q′ → Like (beside R R′) (beside Q Q′)
    joined {R} {R′} {Q} {Q′} (like p q) (like p′ q′) = like (two both p p′)
      (trans (places-++ (skipped R) (skipped R′)) (trans (two _++_ q q′) (sym (places-++ (skipped Q) (skipped Q′)))))

    on  : (f : Nat) (δ : Decisions) (s : Known n) (t : Known m) (h : Hinted n A) (h′ : Hinted m A) (g : Hinted n ⊤) (g′ : Hinted m ⊤)
        → Front h g → Front h′ g′ → JA g → JB g′ → Twin D k g g′ → erase h ≡ erase h′ → IA δ s [] g → IB δ t [] g′ → State s t
        → Like (PA f δ s h) (PB f δ t h′)
    onC : (c : Maybe Bool) (f : Nat) (δ : Decisions) (s : Known n) (t : Known m) (i : ID) (l r : Hinted n A) (l′ r′ : Hinted m A) (u v : Hinted n ⊤) (u′ v′ : Hinted m ⊤)
        → decided i δ ≡ c → Front l u × Front r v → Front l′ u′ × Front r′ v′ → JA u × JA v → JB u′ × JB v′ → Both i × (Twin D k u u′ × Twin D k v v′)
        → erase l ≡ erase l′ → erase r ≡ erase r′ → IA δ s [] (choice i u v) → IB δ t [] (choice i u′ v′) → State s t
        → Like (CA c f δ s i l r) (CB c f δ t i l′ r′)
    onI : (f : Nat) (δ : Decisions) (s : Known n) (t : Known m) (i i′ : ID) → i ≡ i′
        → (l r : Hinted n A) (l′ r′ : Hinted m A) (u v : Hinted n ⊤) (u′ v′ : Hinted m ⊤)
        → Front l u × Front r v → Front l′ u′ × Front r′ v′ → JA u × JA v → JB u′ × JB v′ → Both i × (Twin D k u u′ × Twin D k v v′)
        → erase l ≡ erase l′ → erase r ≡ erase r′ → IA δ s [] (choice i u v) → IB δ t [] (choice i′ u′ v′) → State s t
        → Like (PA f δ s (choice i l r)) (PB f δ t (choice i′ l′ r′))
    onE : {c : Checked n} {c′ : Checked m} (f : Nat) (δ : Decisions) (s : Known n) (t : Known m) (cs : Problem n) (ds : Problem m)
          (h : Hinted n A) (h′ : Hinted m A) (g : Hinted n ⊤) (g′ : Hinted m ⊤) → check n k s cs ≡ c → check m k t ds ≡ c′ → Agree Nothing-owed c c′
        → Front h g → Front h′ g′ → JA g → JB g′ → Twin D k g g′ → erase h ≡ erase h′ → IA δ s cs g → IB δ t ds g′
        → Like (EA c f δ h) (EB c′ f δ h′)
    on f δ s t h h′ (ret _) (ret _) F F′ j j′ w e imp imp′ S =
      let as-it-is p q   = behind {A} n (key as) k f δ s h F imp
          as-it-is p′ q′ = behind {A} m (key bs) k f δ t h′ F′ imp′
      in like (trans p (trans (cong (λ T → status (search f δ T)) e) (sym p′))) (trans (cong places q) (sym (cong places q′)))
    on f δ s t (choice i l r) (choice i′ l′ r′) (choice .i u v) (choice .i′ u′ v′) (refl , F) (refl , F′) j j′ (same , w) e imp imp′ S =
      onI f δ s t i i′ same l r l′ r′ u v u′ v′ F F′ j j′ w (cong lefts e) (cong rights e) imp imp′ S
    on f δ s t fail fail fail fail F F′ j j′ w e imp imp′ S = like refl refl
    on f δ s t (under cs h) (under ds h′) (under .cs g) (under .ds g′) (refl , F) (refl , F′) (p , j) (p′ , j′) (x , w) e imp imp′ S =
      let like y z = onE f δ s t cs ds h h′ g g′ refl refl (after-hint S x) F F′ j j′ w e (λ e v a f → fst (imp e v a f) , p e v f) (λ e v a f → fst (imp′ e v a f) , p′ e v f)
      in like y z
    on f δ s t _ _ (ret _) (choice _ _ _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (ret _) fail F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (ret _) (under _ _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (choice _ _ _) (ret _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (choice _ _ _) fail F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (choice _ _ _) (under _ _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ fail (ret _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ fail (choice _ _ _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ fail (under _ _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (under _ _) (ret _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (under _ _) (choice _ _ _) F F′ j j′ () e imp imp′ S
    on f δ s t _ _ (under _ _) fail F F′ j j′ () e imp imp′ S
    on f δ s t (ret _) _ (choice _ _ _) (choice _ _ _) () F′ j j′ w e imp imp′ S
    on f δ s t fail _ (choice _ _ _) (choice _ _ _) () F′ j j′ w e imp imp′ S
    on f δ s t (under _ _) _ (choice _ _ _) (choice _ _ _) () F′ j j′ w e imp imp′ S
    on f δ s t (choice _ _ _) (ret _) (choice _ _ _) (choice _ _ _) F () j j′ w e imp imp′ S
    on f δ s t (choice _ _ _) fail (choice _ _ _) (choice _ _ _) F () j j′ w e imp imp′ S
    on f δ s t (choice _ _ _) (under _ _) (choice _ _ _) (choice _ _ _) F () j j′ w e imp imp′ S
    on f δ s t (ret _) _ fail fail () F′ j j′ w e imp imp′ S
    on f δ s t (choice _ _ _) _ fail fail () F′ j j′ w e imp imp′ S
    on f δ s t (under _ _) _ fail fail () F′ j j′ w e imp imp′ S
    on f δ s t fail (ret _) fail fail F () j j′ w e imp imp′ S
    on f δ s t fail (choice _ _ _) fail fail F () j j′ w e imp imp′ S
    on f δ s t fail (under _ _) fail fail F () j j′ w e imp imp′ S
    on f δ s t (ret _) _ (under _ _) (under _ _) () F′ j j′ w e imp imp′ S
    on f δ s t (choice _ _ _) _ (under _ _) (under _ _) () F′ j j′ w e imp imp′ S
    on f δ s t fail _ (under _ _) (under _ _) () F′ j j′ w e imp imp′ S
    on f δ s t (under _ _) (ret _) (under _ _) (under _ _) F () j j′ w e imp imp′ S
    on f δ s t (under _ _) (choice _ _ _) (under _ _) (under _ _) F () j j′ w e imp imp′ S
    on f δ s t (under _ _) fail (under _ _) (under _ _) F () j j′ w e imp imp′ S
    onI f δ s t i .i refl l r l′ r′ u v u′ v′ F F′ j j′ w e e′ imp imp′ S =
      let like p q = onC (decided i δ) f δ s t i l r l′ r′ u v u′ v′ refl F F′ j j′ w e e′ imp imp′ S in like p q
    onC (just false) f δ s t i l r l′ r′ u v u′ v′ o (F , _) (F′ , _) (j , _) (j′ , _) (_ , w , _) e e′ imp imp′ S =
      on f δ s t l l′ u u′ F F′ j j′ w e (λ e x a y → imp e x a (follow e false {i} {erase u} {erase v} (a i false o) y))
        (λ e x a y → imp′ e x a (follow e false {i} {erase u′} {erase v′} (a i false o) y)) S
    onC (just true)  f δ s t i l r l′ r′ u v u′ v′ o (_ , F) (_ , F′) (_ , j) (_ , j′) (_ , _ , w) e e′ imp imp′ S =
      on f δ s t r r′ v v′ F F′ j j′ w e′ (λ e x a y → imp e x a (follow e true {i} {erase u} {erase v} (a i true o) y))
        (λ e x a y → imp′ e x a (follow e true {i} {erase u′} {erase v′} (a i true o) y)) S
    onC nothing zero    δ s t i l r l′ r′ u v u′ v′ o F F′ j j′ w e e′ imp imp′ S = like refl refl
    onC nothing (suc f) δ s t i l r l′ r′ u v u′ v′ o (F , G) (F′ , G′) (j , q) (j′ , q′) (x , w , w′) e e′ imp imp′ S = joined
      (through (cost-a false) (cost-b false) (onE f _ s t _ _ l l′ u u′ refl refl (after-choice S i false x) F F′ j j′ w e
        (branch {A} n (key as) k δ s i false (choice i u v) u o (λ e _ p → follow e false {i} {erase u} {erase v} p) imp)
        (branch {A} m (key bs) k δ t i false (choice i u′ v′) u′ o (λ e _ p → follow e false {i} {erase u′} {erase v′} p) imp′)))
      (through (cost-a true) (cost-b true) (onE f _ s t _ _ r r′ v v′ refl refl (after-choice S i true x) G G′ q q′ w′ e′
        (branch {A} n (key as) k δ s i true (choice i u v) v o (λ e _ p → follow e true {i} {erase u} {erase v} p) imp)
        (branch {A} m (key bs) k δ t i true (choice i u′ v′) v′ o (λ e _ p → follow e true {i} {erase u′} {erase v′} p) imp′)))
      where
      cost-a cost-b : Bool → Nat
      cost-a d = looks n k (store s) (owed s ++ told n (key as) k {A} i d)
      cost-b d = looks m k (store t) (owed t ++ told m (key bs) k {A} i d)
      through : (a b : Nat) {R : Report n A} {Q : Report m A} → Like R Q → Like (look-at a R) (look-at b Q)
      through _ _ (like p q) = like p q
    onE f δ s t cs ds h h′ g g′ r r′ both-refuted      F F′ j j′ w e imp imp′ = like refl refl
    onE f δ s t cs ds h h′ g g′ r r′ (both-open a no) F F′ j j′ w e imp imp′ =
      on f δ _ _ h h′ g g′ F F′ j j′ w e (checked {A} n (key as) k δ s _ cs g r imp) (checked {A} m (key bs) k δ t _ ds g′ r′ imp′) (state a no)

  twins-search-alike : (f : Nat) (h : Hinted n A) (h′ : Hinted m A) (g : Hinted n ⊤) (g′ : Hinted m ⊤)
                     → Front h g → Front h′ g′ → JA g → JB g′ → Twin D k g g′ → erase h ≡ erase h′ → Like (begin n (key as) k f h) (begin m (key bs) k f h′)
  twins-search-alike f h h′ g g′ F F′ j j′ w e = on f [] (nothing-known n) (nothing-known m) h h′ g g′ F F′ j j′ w e (at-first n (key as) g) (at-first m (key bs) g′)
    (state {gs = []} {fs = []} (alike (λ ρ → (λ _ → tt) , λ _ → start-all n ρ) (λ ρ → (λ _ → tt) , λ _ → start-all m ρ) refl refl tt tt) λ _ → refl)
    where
    at-first : (n : Nat) (at : Unknown n → ID) (g : Hinted n ⊤) → Implied {⊤} n at [] (nothing-known n) [] g
    at-first n at g e _ _ _ = (start-all n (row {⊤} n at e) , tt) , tt
