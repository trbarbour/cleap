{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15E: the pruned search against the reference, `search` on the tree without its
-- hints. The answers are the same list at every fuel and every budget. The status is the
-- same once the skipped subtrees are settled, and not before.
module CA15E.Sound where

open import Kics.Base
open import Kics.Bag hiding (yes; no)
open import Kics.Runtime hiding (run)
open import CA13H.Language
open import CA13H.Store using (In; start-all)
open import CA13H.Query using (Progress; solved; contradictory; stopped; run; Says; run-says)
open import CA15E.Assignments
open import CA15E.Prune

private variable
  A : Set

Each : {B : Set} → (B → Set) → List B → Set
Each P []       = ⊤
Each P (x ∷ xs) = P x × Each P xs

each-++ : {B : Set} {P : B → Set} (xs : List B) {ys : List B} → Each P xs → Each P ys → Each P (xs ++ ys)
each-++ []       _       q = q
each-++ (x ∷ xs) (p , r) q = p , each-++ xs r q

------------------------------------------------------------------------
-- The row of an assignment: what it gives each unknown

tabulate : (n : Nat) → (Var n → Bool) → Val n
tabulate zero    f = tt
tabulate (suc n) f = tabulate n (λ x → f (inr x)) , f (inl tt)

look-tabulate : (n : Nat) (f : Var n → Bool) (x : Var n) → look n (tabulate n f) x ≡ f x
look-tabulate (suc n) f (inl tt) = refl
look-tabulate (suc n) f (inr x)  = look-tabulate n (λ x → f (inr x)) x

all-++ : (n : Nat) (ρ : Val n) (as : Problem n) {bs : Problem n} → All n ρ as → All n ρ bs → All n ρ (as ++ bs)
all-++ n ρ []       _       q = q
all-++ n ρ (a ∷ as) (h , p) q = h , all-++ n ρ as p q

private
  both-idʳ : (p : Status) → both p exhausted ≡ p
  both-idʳ exhausted = refl
  both-idʳ cut       = refl

  both-cutʳ : (p : Status) → both p cut ≡ cut
  both-cutʳ exhausted = refl
  both-cutʳ cut       = refl

  both-assoc : (p q r : Status) → both (both p q) r ≡ both p (both q r)
  both-assoc exhausted q r = refl
  both-assoc cut       q r = refl

  both-swap : (p q a b : Status) → both (both p q) (both a b) ≡ both (both p a) (both q b)
  both-swap cut       q   a         b = refl
  both-swap exhausted q   exhausted b = refl
  both-swap exhausted q   cut       b = both-cutʳ q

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

-- What the reference visits, with nothing skipped
nodes  : Nat → Decisions → Tree A → Nat
nodesC : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → Nat
nodes m δ (ret _)        = 1
nodes m δ (choice i l r) = suc (nodesC (decided i δ) m δ i l r)
nodes m δ fail           = 1
nodesC (just false) m       δ i l r = nodes m δ l
nodesC (just true)  m       δ i l r = nodes m δ r
nodesC nothing      zero    δ i l r = 0
nodesC nothing      (suc m) δ i l r = nodes m ((i , false) ∷ δ) l + nodes m ((i , true) ∷ δ) r

module _ {n : Nat} {A : Set} where

  reference : Skip n A → Outcome A
  reference u = search (fuel u) (decisions u) (erase (subtree u))

  -- The status and the work of the skipped subtrees, had the reference searched them
  owing : List (Skip n A) → Status
  owing []       = exhausted
  owing (u ∷ us) = both (status (reference u)) (owing us)

  spared : List (Skip n A) → Nat
  spared []       = 0
  spared (u ∷ us) = nodes (fuel u) (decisions u) (erase (subtree u)) + spared us

  owing-++ : (us ws : List (Skip n A)) → owing (us ++ ws) ≡ both (owing us) (owing ws)
  owing-++ []       ws = refl
  owing-++ (u ∷ us) ws = trans (cong (both (status (reference u))) (owing-++ us ws)) (sym (both-assoc (status (reference u)) (owing us) (owing ws)))

  spared-++ : (us ws : List (Skip n A)) → spared (us ++ ws) ≡ spared us + spared ws
  spared-++ []       ws = refl
  spared-++ (u ∷ us) ws = trans (cong (nodes _ (decisions u) _ +_) (spared-++ us ws)) (sym (+-assoc (nodes _ (decisions u) _) (spared us) (spared ws)))

module _ {A : Set} (n : Nat) (key : Var n → ID) where

  row : Assignment → Val n
  row e = tabulate n λ x → e (key x)

  -- The promise of the hints: whoever reaches a success below satisfies them.
  Justified : Hinted n A → Set
  Justified (ret _)        = ⊤
  Justified (choice _ l r) = Justified l × Justified r
  Justified fail           = ⊤
  Justified (under cs h)   = ((e : Assignment) (v : A) → Follows e (erase h) v → All n (row e) cs) × Justified h

  -- What the solver knows is true of an assignment.
  Holds : Assignment → Known n → Set
  Holds e s = In n (row e) (store s) × All n (row e) (owed s)

  -- Every success below, under these decisions, satisfies what is known, and `cs`.
  Implied : Decisions → Known n → Problem n → Hinted n A → Set
  Implied δ s cs h = (e : Assignment) (v : A) → Agrees δ e → Follows e (erase h) v → Holds e s × All n (row e) cs

  ------------------------------------------------------------------------
  -- One check

  Learnt : Assignment → Checked n → Set
  Learnt e refuted     = ⊥
  Learnt e (open-as s) = Holds e s

  -- What was true stays true, whatever the budget. So a refutation is right.
  check-keeps : (k : Nat) (s : Known n) (cs : Problem n) (e : Assignment) → Holds e s → All n (row e) cs → Learnt e (check n k s cs)
  check-keeps k s cs e (m , o) c = by (run n k (store s) (owed s ++ cs)) (run-says n k (store s) (owed s ++ cs))
    where
    now = m , all-++ n (row e) (owed s) o c
    by : (r : Progress n) → Says n r (λ ρ → In n ρ (store s) × All n ρ (owed s ++ cs)) → Learnt e (result r)
    by (solved σ)     says = snd (says (row e)) now , tt
    by contradictory  says = says (row e) now
    by (stopped σ ds) says = snd (says (row e)) now

  bindings-hold : (e : Assignment) (i : ID) (b : Bool) → e i ≡ b → (xs : List (Var n)) → All n (row e) (bindings key i b xs)
  bindings-hold e i b p []       = tt
  bindings-hold e i b p (x ∷ xs) with sameID (key x) i | same-key (key x) i
  ... | false | _ = bindings-hold e i b p xs
  ... | true  | s = trans (look-tabulate n _ x) (trans (cong e (s refl)) p) , bindings-hold e i b p xs

  refuted-barren : (k : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A)
                 → Implied δ s cs h → check n k s cs ≡ refuted → Barren δ (erase h)
  refuted-barren k δ s cs h imp r d = let e , a , f = assign δ (erase h) d ; hs , c = imp e _ a f in
    subst (Learnt e) r (check-keeps k s cs e hs c)

  -- The tree reads nothing but unknowns of the context.
  Closed : Hinted n A → Set
  Closed (ret _)        = ⊤
  Closed (choice i l r) = Σ (Var n) (λ x → key x ≡ i) × (Closed l × Closed r)
  Closed fail           = ⊤
  Closed (under _ h)    = Closed h

  ------------------------------------------------------------------------
  -- The comparison

  module _ (k : Nat) where

    private
      P  = prune n key k {A}
      PC = pruneC n key k {A}
      E  = enter n key k {A}
      EC = enterC n key k {A}

    record Same (R : Report n A) (o : Outcome A) (w : Nat) (D : A → Set) : Set where
      constructor agreeing
      field
        answers-same : found R ≡ answers o
        status-same  : both (walked R) (owing (skipped R)) ≡ status o
        work-same    : visits R + spared (skipped R) ≡ w
        barren       : Each (λ u → Barren (decisions u) (erase (subtree u))) (skipped R)
        complete     : Exhausted (walked R) → {v : A} → v ∈ found R ≅ D v
    open Same public

    private
      nothing-found : (m : Nat) (δ : Decisions) (t : Tree A) → Barren δ t → [] ≡ answers (search m δ t)
      nothing-found m δ t no = by (answers (search m δ t)) (sound m δ t)
        where
        by : (xs : List A) → ({v : A} → v ∈ xs → Derivation δ t v) → [] ≡ xs
        by []       f = refl
        by (x ∷ xs) f = ⊥-elim (no (f (inl refl)))

      none : {B C : Set} → (B → ⊥) → (C → ⊥) → B ≅ C
      none f g = iso (λ b → ⊥-elim (f b)) (λ c → ⊥-elim (g c)) (λ b → ⊥-elim (f b)) (λ c → ⊥-elim (g c))

      start-branch : (δ : Decisions) (s : Known n) (i : ID) (b : Bool) (l r c : Hinted n A) → decided i δ ≡ nothing
                   → ((e : Assignment) (v : A) → Follows e (erase c) v → FollowsC b e (erase l) (erase r) v)
                   → Implied δ s [] (choice i l r) → Implied ((i , b) ∷ δ) s (told n key k {A} i b) c
      start-branch δ s i b l r c o into imp e v a f = let p = agrees-newest i b δ e a in
        fst (imp e v (agrees-less i b δ e o a) (follow e b {i} {erase l} {erase r} p (into e v f))) , bindings-hold e i b p (vars n)

    look-same : (c : Nat) {R : Report n A} {o : Outcome A} {w : Nat} {D : A → Set} → Same R o w D → Same (look-at c R) o w D
    look-same c (agreeing a b d e f) = agreeing a b d e f

    prune-same  : (m : Nat) (δ : Decisions) (s : Known n) (h : Hinted n A) → Justified h → Implied δ s [] h
                → Same (P m δ s h) (search m δ (erase h)) (nodes m δ (erase h)) (Derivation δ (erase h))
    pruneC-same : (c : Maybe Bool) (m : Nat) (δ : Decisions) (s : Known n) (i : ID) (l r : Hinted n A) → decided i δ ≡ c
                → Justified l × Justified r → Implied δ s [] (choice i l r)
                → Same (PC c m δ s i l r) (searchC c m δ i (erase l) (erase r)) (nodesC c m δ i (erase l) (erase r)) (DerivationC c δ i (erase l) (erase r))
    enter-same  : (c : Checked n) (m : Nat) (δ : Decisions) (s : Known n) (cs : Problem n) (h : Hinted n A) → check n k s cs ≡ c
                → Justified h → Implied δ s cs h
                → Same (EC c m δ h) (search m δ (erase h)) (nodes m δ (erase h)) (Derivation δ (erase h))
    prune-same m δ s (ret w) j imp = agreeing refl refl refl tt λ _ → ∈-one
    prune-same m δ s (choice i l r) j imp with pruneC-same (decided i δ) m δ s i l r refl j imp
    ... | agreeing a b w e f = agreeing a b (cong suc w) e f
    prune-same m δ s fail j imp = agreeing refl refl refl tt λ _ → id≅
    prune-same m δ s (under cs h) (p , j) imp = look-same (looks n k (store s) (owed s ++ cs))
      (enter-same (check n k s cs) m δ s cs h refl j λ e v a f → fst (imp e v a f) , p e v f)
    pruneC-same (just false) m δ s i l r o (jl , jr) imp = prune-same m δ s l jl λ e v a f →
      imp e v a (follow e false {i} {erase l} {erase r} (a i false o) f)
    pruneC-same (just true)  m δ s i l r o (jl , jr) imp = prune-same m δ s r jr λ e v a f →
      imp e v a (follow e true {i} {erase l} {erase r} (a i true o) f)
    pruneC-same nothing zero δ s i l r o j imp = agreeing refl refl refl tt λ ()
    pruneC-same nothing (suc m) δ s i l r o (jl , jr) imp = join-same
      (look-same (looks n k (store s) (owed s ++ T false)) (enter-same _ m _ s (T false) l refl jl (start-branch δ s i false l r l o (λ _ _ f → f) imp)))
      (look-same (looks n k (store s) (owed s ++ T true))  (enter-same _ m _ s (T true)  r refl jr (start-branch δ s i true  l r r o (λ _ _ f → f) imp)))
      where
      T = told n key k {A} i
      join-same : {R Q : Report n A} {o p : Outcome A} {w x : Nat} {D F : A → Set}
                → Same R o w D → Same Q p x F → Same (beside R Q) (join o p) (w + x) (λ v → D v ⊎ F v)
      join-same {R} {Q} (agreeing a b w e f) (agreeing a′ b′ w′ e′ f′) = agreeing
        (cong₂ _++_ a a′)
        (trans (cong (both (both (walked R) (walked Q))) (owing-++ (skipped R) (skipped Q)))
               (trans (both-swap (walked R) (walked Q) (owing (skipped R)) (owing (skipped Q))) (cong₂ both b b′)))
        (trans (cong ((visits R + visits Q) +_) (spared-++ (skipped R) (skipped Q)))
               (trans (+-swap (visits R) (visits Q) (spared (skipped R)) (spared (skipped Q))) (cong₂ _+_ w w′)))
        (each-++ (skipped R) e e′)
        λ x → let l , r = both-exhausted (walked R) (walked Q) x in ∈-++ (found R) ∘≅ (f l ⊎≅ f′ r)
    enter-same refuted m δ s cs h r j imp = let no = refuted-barren k δ s cs h imp r in agreeing
      (nothing-found m δ (erase h) no) (both-idʳ _) (+-zero _) (no , tt) λ _ → none (λ ()) no
    enter-same (open-as t) m δ s cs h r j imp = prune-same m δ t h j λ e v a f →
      let hs , c = imp e v a f in subst (Learnt e) r (check-keeps k s cs e hs c) , tt

    ----------------------------------------------------------------------
    -- Whole searches: nothing is decided and nothing known

    begin : Nat → Hinted n A → Report n A
    begin m h = P m [] (nothing-known n) h

    begin-same : (m : Nat) (h : Hinted n A) → Justified h
               → Same (begin m h) (search m [] (erase h)) (nodes m [] (erase h)) (Derivation [] (erase h))
    begin-same m h j = prune-same m [] (nothing-known n) h j λ e _ _ _ → (start-all n (row e) , tt) , tt

    same-answers : (m : Nat) (h : Hinted n A) → Justified h → found (begin m h) ≡ answers (search m [] (erase h))
    same-answers m h j = answers-same (begin-same m h j)

    -- Nodes visited and nodes spared are together those of the reference.
    work-splits : (m : Nat) (h : Hinted n A) → Justified h → visits (begin m h) + spared (skipped (begin m h)) ≡ nodes m [] (erase h)
    work-splits m h j = work-same (begin-same m h j)

    -- If the walked part wasn't cut, the answers are all there are, at any fuel. The
    -- reference may still say `cut`.
    all-there : (m : Nat) (h : Hinted n A) → Justified h → Exhausted (walked (begin m h)) → {v : A} → v ∈ found (begin m h) ≅ Derivation [] (erase h) v
    all-there m h j = complete (begin-same m h j)

    -- Every skipped subtree is without a derivation. So more fuel finds nothing there.
    skipped-barren : (m : Nat) (h : Hinted n A) → Justified h → Each (λ u → Barren (decisions u) (erase (subtree u))) (skipped (begin m h))
    skipped-barren m h j = barren (begin-same m h j)
