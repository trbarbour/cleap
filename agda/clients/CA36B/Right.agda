{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36B, the theorem about the walk. If `dead` says yes only where no way that agrees has a row, then
-- the report has the ordinary search's rows in its order. Its status, together with that of the skipped
-- subtrees, is the ordinary one, and the nodes visited and spared are the ordinary ones. For every budget,
-- fuel and decisions before the search. The proof follows CA15E.Sound, with one more reason to skip.
module CA36B.Right where

open import Kics.Base
open import Kics.Bag hiding (yes; no)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (Store; In; start-all)
open import CA15E.Assignments
open import CA15E.Prune hiding (settle; settle-one; finish)
open import CA15E.Sound using (Each; each-++; owing; owing-++; spared; spared-++; nodes; nodesC; Justified; Holds; Learnt; check-keeps; refuted-barren; bindings-hold; row; look-tabulate)
open import CA20F.Judge using (settle; settle-right; Sure)
open import CA36B.Walk

private
  both-idʳ : (p : Status) → both p exhausted ≡ p
  both-idʳ exhausted = refl
  both-idʳ cut       = refl

  both-swap : (p q a b : Status) → both (both p q) (both a b) ≡ both (both p a) (both q b)
  both-swap cut       q         a         b = refl
  both-swap exhausted q         exhausted b = refl
  both-swap exhausted exhausted cut       b = refl
  both-swap exhausted cut       cut       b = refl

  cong₂ : {B C D : Set} (f : B → C → D) {x x′ : B} {y y′ : C} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
  cong₂ f refl refl = refl

  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)
  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)
  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)
  +-comm : (a b : Nat) → a + b ≡ b + a
  +-comm zero    b = sym (+-zero b)
  +-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))
  +-swap : (a b c d : Nat) → (a + b) + (c + d) ≡ (a + c) + (b + d)
  +-swap a b c d = trans (+-assoc a b (c + d)) (trans (cong (a +_)
    (trans (sym (+-assoc b c d)) (trans (cong (_+ d) (+-comm b c)) (+-assoc c b d)))) (sym (+-assoc a c (b + d))))

------------------------------------------------------------------------
-- 1. What is known is true of every way that agrees and fits the store.

agrees-and : (i : ID) (b : Bool) (δ : Decisions) (e : Assignment) → e i ≡ b → Agrees δ e → Agrees ((i , b) ∷ δ) e
agrees-and i b δ e p a j c d with sameID j i | same-key j i
... | false | _ = a j c d
... | true  | s = trans (cong e (s refl)) (trans p (out d))
  where
  out : {b c : Bool} → just b ≡ just c → b ≡ c
  out {b} q = cong (λ { nothing → b ; (just c) → c }) q

module _ {A : Set} where

  settled-agree : (n : Nat) (key : Var n → ID) (σ : Store n) (δ : Decisions) (e : Assignment) → In n (row {A} n key e) σ → Agrees δ e → Agrees (settled-bits n key σ δ) e
  settled-agree zero    key σ       δ e m       a = a
  settled-agree (suc n) key (σ , d) δ e (m , h) a = by d h (settled-agree n (λ x → key (inr x)) σ δ e m a)
    where
    by : (d : _) → CA13H.Store.Defined n (row {A} n (λ x → key (inr x)) e) (e (key (inl tt))) d → {γ : Decisions} → Agrees γ e → Agrees (with-form d (key (inl tt)) γ) e
    by nothing             h a = a
    by (just (b , nothing)) h {γ} a = agrees-and _ b γ e h a
    by (just (_ , just _))  h a = a

  facts-agree : (w : Bool) (n : Nat) (key : Var n → ID) (σ : Store n) (δ : Decisions) (e : Assignment) → In n (row {A} n key e) σ → Agrees δ e → Agrees (facts w n key σ δ) e
  facts-agree true  = settled-agree
  facts-agree false = λ n key σ δ e _ a → a

-- The decisions before the search hold as constraints.
given-hold : {A : Set} (n : Nat) (key : Var n → ID) (δ : Decisions) (e : Assignment) → Agrees δ e → (xs : List (Var n)) → All n (row {A} n key e) (bits-given key δ xs)
given-hold n key δ e a []       = tt
given-hold {A} n key δ e a (x ∷ xs) with decided (key x) δ | a (key x)
... | nothing | _ = given-hold {A} n key δ e a xs
... | just b  | h = trans (look-tabulate n (λ y → e (key y)) x) (h b refl) , given-hold {A} n key δ e a xs

------------------------------------------------------------------------
-- 2. The walk

module _ {A : Set} (n : Nat) (key : Var n → ID) (k : Nat) (w : Bool) (dead : Decisions → Bool) (goal : Tree A) where

  -- Where `dead` says yes, no way that agrees has a row.
  Dead-right : Set
  Dead-right = (δ : Decisions) → dead δ ≡ true → (e : Assignment) → Agrees δ e → (v : A) → Follows e goal v → ⊥

  open Search n key k w dead {A}

  -- What a row below tells: what the solver knows, what it's told, and that it's a row of the whole query
  Below : Decisions → Known n → Problem n → Hinted n A → Set
  Below δ s cs h = (e : Assignment) (v : A) → Agrees δ e → Follows e (erase h) v → (Holds {A} n key e s × All n (row {A} n key e) cs) × Follows e goal v

  private



    record Fine (M : Made n A) (o : Outcome A) (w : Nat) : Set where
      constructor fine
      field
        rows-same   : found (report-of M) ≡ answers o
        status-same : both (walked (report-of M)) (owing (skipped (report-of M))) ≡ status o
        work-same   : visits (report-of M) + spared (skipped (report-of M)) ≡ w

    nothing-found : (m : Nat) (δ : Decisions) (t : Tree A) → Barren δ t → [] ≡ answers (search m δ t)
    nothing-found m δ t no = by (answers (search m δ t)) (sound m δ t)
      where
      by : (xs : List A) → ({v : A} → v ∈ xs → Derivation δ t v) → [] ≡ xs
      by []       f = refl
      by (x ∷ xs) f = ⊥-elim (no (f (inl refl)))

    skipped-fine : (m : Nat) (δ : Decisions) (h : Hinted n A) (a x r : Nat) → Barren δ (erase h)
                 → Fine (made [] exhausted (skip m δ h ∷ []) 0 a x r) (search m δ (erase h)) (nodes m δ (erase h))
    skipped-fine m δ h a x r no = fine (nothing-found m δ (erase h) no) (both-idʳ _) (+-zero _)

    asked-fine : (M : Made n A) {o : Outcome A} {w : Nat} → Fine M o w → Fine (one-asked M) o w
    asked-fine (made _ _ _ _ _ _ _) (fine a b c) = fine a b c

    visit-fine : (M : Made n A) {o : Outcome A} {w : Nat} → Fine M o w → Fine (one-visit M) o (suc w)
    visit-fine (made _ _ _ _ _ _ _) (fine a b c) = fine a b (cong suc c)

    two-fine : (M N : Made n A) {o p : Outcome A} {w x : Nat} → Fine M o w → Fine N p x → Fine (two M N) (join o p) (w + x)
    two-fine (made xs w us t _ _ _) (made ys w′ us′ t′ _ _ _) (fine a b c) (fine a′ b′ c′) = fine
      (cong₂ _++_ a a′)
      (trans (cong (both (both w w′)) (owing-++ us us′)) (trans (both-swap w w′ (owing us) (owing us′)) (cong₂ both b b′)))
      (trans (cong ((t + t′) +_) (spared-++ us us′)) (trans (+-swap t t′ (spared us) (spared us′)) (cong₂ _+_ c c′)))

  module _ (ok : Dead-right) where

    private
      T : ID → Bool → Problem n
      T = told n key k {A}

      branch : (δ : Decisions) (s : Known n) (i : ID) (b : Bool) (l r c : Hinted n A) → decided i δ ≡ nothing
             → ((e : Assignment) (v : A) → Follows e (erase c) v → FollowsC b e (erase l) (erase r) v)
             → Below δ s [] (choice i l r) → Below ((i , b) ∷ δ) s (T i b) c
      branch δ s i b l r c o into imp e v a f =
        let p = agrees-newest i b δ e a
            hs , g = imp e v (agrees-less i b δ e o a) (follow e b {i} {erase l} {erase r} p (into e v f))
        in (fst hs , bindings-hold {A} n key e i b p (vars n)) , g

    walk-fine  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Justified {A} n key h → Below δ s [] h
               → Fine (walk m δ s h) (search m δ (erase h)) (nodes m δ (erase h))
    walkC-fine : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → decided i δ ≡ c
               → Justified {A} n key l × Justified {A} n key r → Below δ s [] (choice i l r)
               → Fine (walkC c m δ s i l r) (searchC c m δ i (erase l) (erase r)) (nodesC c m δ i (erase l) (erase r))
    walkE-fine : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → check n k s cs ≡ c
               → Justified {A} n key h → Below δ s cs h
               → Fine (walkE c m δ h) (search m δ (erase h)) (nodes m δ (erase h))
    walkD-fine : (d : Bool) (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → dead (facts w n key (store s) δ) ≡ d
               → Justified {A} n key h → Below δ s [] h
               → Fine (walkD d m δ s h) (search m δ (erase h)) (nodes m δ (erase h))
    walk-fine m δ s (ret v)        j       imp = fine refl refl refl
    walk-fine m δ s (choice i l r) j       imp = visit-fine _ (walkC-fine (decided i δ) m δ s i l r refl j imp)
    walk-fine m δ s fail           j       imp = fine refl refl refl
    walk-fine m δ s (under cs h)   (p , j) imp = walkE-fine (check n k s cs) m δ s cs h refl j λ e v a f → let (hs , _) , g = imp e v a f in (hs , p e v f) , g
    walkC-fine (just false) m δ s i l r o (jl , jr) imp = walk-fine m δ s l jl λ e v a f → imp e v a (follow e false {i} {erase l} {erase r} (a i false o) f)
    walkC-fine (just true)  m δ s i l r o (jl , jr) imp = walk-fine m δ s r jr λ e v a f → imp e v a (follow e true {i} {erase l} {erase r} (a i true o) f)
    walkC-fine nothing zero δ s i l r o j imp = fine refl refl refl
    walkC-fine nothing (suc m) δ s i l r o (jl , jr) imp = two-fine _ _
      (walkE-fine (check n k s (T i false)) m _ s (T i false) l refl jl (branch δ s i false l r l o (λ _ _ f → f) imp))
      (walkE-fine (check n k s (T i true))  m _ s (T i true)  r refl jr (branch δ s i true  l r r o (λ _ _ f → f) imp))
    walkE-fine refuted     m δ s cs h r j imp = skipped-fine m δ h 0 0 1 (refuted-barren n key k δ s cs h (λ e v a f → fst (imp e v a f)) r)
    walkE-fine (open-as t) m δ s cs h r j imp = asked-fine _ (walkD-fine (dead (facts w n key (store t) δ)) m δ t h refl j λ e v a f →
      let (hs , c) , g = imp e v a f in (subst (Learnt {A} n key e) r (check-keeps {A} n key k s cs e hs c) , tt) , g)
    walkD-fine false m δ s h r j imp = walk-fine m δ s h j imp
    walkD-fine true  m δ s h r j imp = skipped-fine m δ h 0 1 0 λ d →
      let e , a , f = assign δ (erase h) d
          ((i , _) , _) , g = imp e _ a f
      in ok _ r e (facts-agree {A} w n key (store s) δ e i a) _ g

    ----------------------------------------------------------------------
    -- 3. Whole searches

    module _ (m : Nat) (δ : Decisions) (h : Hinted n A) (j : Justified {A} n key h) (whole : erase h ≡ goal) where

      private
        F : Fine (start-from m δ h) (search m δ goal) (nodes m δ goal)
        F = subst (λ t → Fine (start-from m δ h) (search m δ t) (nodes m δ t)) whole
          (walkE-fine (check n k (nothing-known n) (bits-given key δ (vars n))) m δ (nothing-known n) (bits-given key δ (vars n)) h refl j
            λ e v a f → ((start-all n (row {A} n key e) , tt) , given-hold {A} n key δ e a (vars n)) , subst (λ t → Follows e t v) whole f)

      -- The rows, in order and with repetitions
      rows-right : found (report-of (start-from m δ h)) ≡ answers (search m δ goal)
      rows-right = Fine.rows-same F

      -- Nodes touched and nodes spared are together those of the ordinary search.
      work-right : visits (report-of (start-from m δ h)) + spared (skipped (report-of (start-from m δ h))) ≡ nodes m δ goal
      work-right = Fine.work-same F

      -- With the status, if the list of keys is good enough for what was skipped, and for the whole tree
      outcome-right : (b : Bool) (js : List ID) → (b ≡ true → exhausted ≡ status (search m δ goal)) → Each (Sure (just js)) (skipped (report-of (start-from m δ h)))
                    → finished b js (start-from m δ h) ≡ search m δ goal
      outcome-right b js all sure = by b all (start-from m δ h) F sure
        where
        by : (b : Bool) → (b ≡ true → exhausted ≡ status (search m δ goal)) → (M : Made n A) → Fine M (search m δ goal) (nodes m δ goal)
           → Each (Sure (just js)) (skipped (report-of M)) → finished b js M ≡ search m δ goal
        by true  all (made xs w us _ _ _ _) (fine a _ _) _    = cong₂ outcome a (all refl)
        by false all (made xs w us _ _ _ _) (fine a b _) sure = trans (cong (λ s → outcome xs (both w s)) (settle-right (just js) us sure)) (cong₂ outcome a b)
