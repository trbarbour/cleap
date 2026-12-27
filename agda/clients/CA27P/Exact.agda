{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27P, the theorems for blocks of a request. The rows by number are the list of all
-- successful rows in the order of the request. If no row has two blocks, numbers and rows
-- correspond one to one. For the blocks of a plan both the search's own successes (CA25F) and
-- the absence of shared rows are proved, for every fuel and without coverage.
module CA27P.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (each ; to ; from ; sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (every ; some ; left ; right ; exact)
open import CA13H.Brute using (same ; every)
open import CA13H.Language using (Val ; _⇔_)
open import CA13H.Store using (Form ; Store ; val ; In ; Defined)
open import CA14C.Order using (each-map ; each-++)
open import CA14C.Paths using (reflect)
open import CA14C.Program using (Keys ; Bits ; Sat ; Guards ; satisfies ; check ; test ; draw ; program ; same-bit ; keep-if ; select ; map ; rows ; _≐_ ; bit)
open import CA15A.Solve using (store ; Member ; store-means ; same-rows)
open import CA15A.Translate using (row ; aged ; row-aged ; aged-row)
open import CA15C.Finite using (size)
open import CA18D.Word using (need ; known ; shut ; shut-more ; open-keys ; open-keys-cong ; open-keysC ; consistent ; length)
open import CA18D.Word using () renaming (Consistent to Consistent-row)
open import CA18D.Paths using (fitting-once)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA19B.Table using (unguarded)
open import CA19B.Told using (satisfies-++ ; told ; told-right)
open import CA20C.Assign using (draws ; assigned ; side ; or-false ; fate ; fateC ; Respects ; respects-more ; assigned-respects)
open import CA20C.Ends using (Kind ; won ; lost ; halted ; End ; step ; returned)
open import CA20C.Order using (assignments)
open import CA20C.Partition using (Covers)
open import CA21G.Position using (Place)
open import CA22G.Exact using (_!_ ; mapped)
open import CA24L.Slice using (own-place)
open import CA25F.Select using (Won ; selected)
open import CA25F.Exact using (won-row ; exact) renaming (successes to searched-successes)
open import CA26F.Block using (place ; carried)
open import CA26F.Exact using (place-value ; carried-right ; succeeds)
open import CA27P.Apart
open import CA27P.Blocks
open import CA27P.Merge
open import CA27P.Order

private variable
  A B C X : Set

private
  two : {P Q R : Set} (f : P → Q → R) {a a′ : P} {b b′ : Q} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
  two f refl refl = refl

  true≢false : true ≡ false → ⊥
  true≢false ()

  nothing≢just : {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  same-just : {a b : A} → just a ≡ just b → a ≡ b
  same-just {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  or-else : (b : Bool) → (b ≡ true) ⊎ (b ≡ false)
  or-else true  = inl refl
  or-else false = inr refl

  agree : (a b : Bool) → (a ≡ true) ⇔ (b ≡ true) → a ≡ b
  agree true  b     h = sym (fst h refl)
  agree false true  h = snd h refl
  agree false false h = refl

  both-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  both-true true b e = refl , e

  map-map : (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ x → g (h x)) xs
  map-map g h []       = refl
  map-map g h (x ∷ xs) = cong (g (h x) ∷_) (map-map g h xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  map-each : (g : B → C) (h : A → List B) (xs : List A) → map g (each xs h) ≡ each xs (λ x → map g (h x))
  map-each g h []       = refl
  map-each g h (x ∷ xs) = trans (map-++ g (h x) (each xs h)) (cong (map g (h x) ++_) (map-each g h xs))

  each-same : (g h : A → List B) → ((x : A) → g x ≡ h x) → (xs : List A) → each xs g ≡ each xs h
  each-same g h e []       = refl
  each-same g h e (x ∷ xs) = two _++_ (e x) (each-same g h e xs)

  !-map : (g : A → B) (xs : List A) (k : Nat) → map g xs ! k ≡ mapped g (xs ! k)
  !-map g []       k       = refl
  !-map g (x ∷ xs) zero    = refl
  !-map g (x ∷ xs) (suc k) = !-map g xs k

  !-below : (xs ys : List A) (k : Nat) → (k < size xs) ≡ true → (xs ++ ys) ! k ≡ xs ! k
  !-below (x ∷ xs) ys zero    e = refl
  !-below (x ∷ xs) ys (suc k) e = !-below xs ys k e

  !-above : (xs ys : List A) (k : Nat) → (k < size xs) ≡ false → (xs ++ ys) ! k ≡ ys ! (k - size xs)
  !-above []       ys k       e = refl
  !-above (x ∷ xs) ys (suc k) e = !-above xs ys k e

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  map-put : (g : A → B) (b : Bool) (x : A) (xs : List A) → map g (put-if b x xs) ≡ put-if b (g x) (map g xs)
  map-put g true  x xs = refl
  map-put g false x xs = refl

  single : X → Weighed X
  single x = 1 , x

  weight-single : (xs : List X) → weight (map single xs) ≡ size xs
  weight-single []       = refl
  weight-single (_ ∷ xs) = cong suc (weight-single xs)

------------------------------------------------------------------------
-- 1. A store has a row exactly if the row satisfies its conditions.

private
  same-exact : (a b : Bool) → (same a b ≡ true) ⇔ (a ≡ b)
  same-exact true  true  = (λ _ → refl) , λ _ → refl
  same-exact true  false = (λ ()) , λ ()
  same-exact false true  = (λ ()) , λ ()
  same-exact false false = (λ _ → refl) , λ _ → refl

  has-in : (n : Nat) (σ : Store n) (θ : Val n) → (has n σ θ ≡ true) ⇔ In n θ σ
  has-in zero    σ       θ       = (λ _ → tt) , λ _ → refl
  has-in (suc n) (σ , h) (θ , b) = (λ e → let p , q = both-true (has n σ θ) _ e in fst (has-in n σ θ) p , fst (fits h) q)
                                 , λ (p , q) → trans (cong (_&& allows n h θ b) (snd (has-in n σ θ) p)) (snd (fits h) q)
    where
    fits : (h : Maybe (Form n)) → (allows n h θ b ≡ true) ⇔ Defined n θ b h
    fits nothing  = (λ _ → tt) , λ _ → refl
    fits (just h) = same-exact b (val n θ h)

having-passing : (m : Nat) (bs : List (Block m X)) (θ : Val m) → having m (solved-blocks m bs) θ ≡ map single (passing m bs (row m θ))
having-passing m []              θ = refl
having-passing m ((gs , x) ∷ bs) θ = trans (by (store m gs) (store-means m gs θ)) (trans (cong (put-if (satisfies m gs (row m θ)) (single x)) (having-passing m bs θ)) (sym (map-put single (satisfies m gs (row m θ)) x (passing m bs (row m θ)))))
  where
  r = reflect m gs (row m θ)
  by : (s : Maybe (Store m)) → Member m s θ ⇔ Sat m (row m θ) gs → having m (with-store s x (solved-blocks m bs)) θ ≡ put-if (satisfies m gs (row m θ)) (single x) (having m (solved-blocks m bs) θ)
  by nothing  h = off (or-else (satisfies m gs (row m θ)))
    where
    off : (satisfies m gs (row m θ) ≡ true) ⊎ (satisfies m gs (row m θ) ≡ false) → having m (solved-blocks m bs) θ ≡ put-if (satisfies m gs (row m θ)) (single x) (having m (solved-blocks m bs) θ)
    off (inl e) = ⊥-elim (snd h (to r e))
    off (inr e) = cong (λ b → put-if b (single x) (having m (solved-blocks m bs) θ)) (sym e)
  by (just σ) h = cong (λ b → put-if b (single x) (having m (solved-blocks m bs) θ)) (agree _ _ ((λ e → from r (fst h (fst (has-in m σ θ) e))) , λ e → snd (has-in m σ θ) (snd h (to r e))))

------------------------------------------------------------------------
-- 2. The rows by number, for any blocks

some : List X → Bool
some []      = false
some (_ ∷ _) = true

module _ (m : Nat) (bs : List (Block m X)) where

  private
    SB = solved-blocks m bs

    found-at : Bits m → List (Bits m × X)
    found-at ρ = map (ρ ,_) (passing m bs ρ)

    weights : (θ : Val m) → weight (having m SB θ) ≡ size (passing m bs (row m θ))
    weights θ = trans (cong weight (having-passing m bs θ)) (weight-single (passing m bs (row m θ)))

    one-of : (θ : Val m) (k : Nat) → labelled m (spot θ (having m SB θ) k) (having m SB θ ! k) ≡ found-at (row m θ) ! k
    one-of θ k = trans (cong (labelled m (spot θ (having m SB θ) k)) (trans (cong (_! k) (having-passing m bs θ)) (!-map single P k))) (trans (on (P ! k)) (sym (!-map (row m θ ,_) P k)))
      where
      P = passing m bs (row m θ)
      on : (o : Maybe X) → labelled m (spot θ (having m SB θ) k) (mapped single o) ≡ mapped (row m θ ,_) o
      on nothing  = refl
      on (just _) = refl

  -- For every number, too large ones included: then both sides are `nothing`.
  chosen-is : (k : Nat) → chosen m SB k ≡ successes m bs ! k
  chosen-is k = trans (cong (served m) (pick-is m SB k)) (trans (all (every m) k) (cong (λ ρs → each ρs found-at ! k) (same-rows m)))
    where
    all : (θs : List (Val m)) (k : Nat) → served m (at (table-of m SB θs) k) ≡ each (map (row m) θs) found-at ! k
    all []       k = refl
    all (θ ∷ θs) k = by (or-else (k < weight (having m SB θ)))
      where
      here = found-at (row m θ)
      later = each (map (row m) θs) found-at
      sizes : weight (having m SB θ) ≡ size here
      sizes = trans (weights θ) (sym (size-map (row m θ ,_) (passing m bs (row m θ))))
      by : ((k < weight (having m SB θ)) ≡ true) ⊎ ((k < weight (having m SB θ)) ≡ false) → served m (at (table-of m SB (θ ∷ θs)) k) ≡ (here ++ later) ! k
      by (inl e) = trans (cong (λ c → served m (at-one c θ (having m SB θ) (table-of m SB θs) k)) e) (trans (one-of θ k) (sym (!-below here later k (trans (cong (k <_) (sym sizes)) e))))
      by (inr e) = trans (cong (λ c → served m (at-one c θ (having m SB θ) (table-of m SB θs) k)) e)
        (trans (all θs (k - weight (having m SB θ))) (trans (cong (λ w → later ! (k - w)) sizes) (sym (!-above here later k (trans (cong (k <_) (sym sizes)) e)))))

  -- How many numbers there are, before any row is made
  how-many-is : how-many m SB ≡ size (successes m bs)
  how-many-is = trans (total-is m SB) (trans (all (every m)) (cong (λ ρs → size (each ρs found-at)) (same-rows m)))
    where
    all : (θs : List (Val m)) → in-all (table-of m SB θs) ≡ size (each (map (row m) θs) found-at)
    all []       = refl
    all (θ ∷ θs) = trans (two _+_ (trans (weights θ) (sym (size-map (row m θ ,_) (passing m bs (row m θ))))) (all θs)) (sym (size-++ (found-at (row m θ)) (each (map (row m) θs) found-at)))

  private
    there-is : (ρ : Bits m) → snd (before m SB (aged m ρ)) ≡ map single (passing m bs ρ)
    there-is ρ = trans (before-has m SB (aged m ρ)) (trans (having-passing m bs (aged m ρ)) (cong (λ ρ → map single (passing m bs ρ)) (row-aged m ρ)))

  -- A row without a block has no number,
  no-number : (ρ : Bits m) → passing m bs ρ ≡ [] → number-of m SB ρ ≡ nothing
  no-number ρ e = cong (λ xs → numbered (fst (before m SB (aged m ρ)) , xs)) (trans (there-is ρ) (cong (map single) e))

  -- and any other row has one, which gives the row and its first block.
  number-chosen : (ρ : Bits m) (x : X) (xs : List X) → passing m bs ρ ≡ x ∷ xs → Σ Nat λ k → (number-of m SB ρ ≡ just k) × (chosen m SB k ≡ just (ρ , x))
  number-chosen ρ x xs e = r , cong (λ ys → numbered (r , ys)) here , trans (cong (served m) (trans (cong (pick m SB) (sym (end r)))
      (number-row m SB θ 0 (trans (cong (λ ys → 0 < weight ys) (trans (sym (before-has m SB θ)) here)) refl))))
      (trans (cong (λ ys → labelled m (spot θ ys 0) (ys ! 0)) (trans (sym (before-has m SB θ)) here)) (cong (λ ρ → just (ρ , x)) (row-aged m ρ)))
    where
    θ = aged m ρ
    r = fst (before m SB θ)
    here : snd (before m SB θ) ≡ single x ∷ map single xs
    here = trans (there-is ρ) (cong (map single) e)
    end : (a : Nat) → a + 0 ≡ a
    end zero    = refl
    end (suc a) = cong suc (end a)

  ----------------------------------------------------------------------
  -- 3. If no row has two blocks

  module _ (apart : Apart m bs) where

    -- The number of the row that a number gives is that number.
    chosen-number : (k : Nat) (ρ : Bits m) (x : X) → chosen m SB k ≡ just (ρ , x) → number-of m SB ρ ≡ just k
    chosen-number k ρ x = by (pick m SB k) refl
      where
      by : (o : Maybe (Spot m X)) → pick m SB k ≡ o → served m o ≡ just (ρ , x) → number-of m SB ρ ≡ just k
      by nothing  q ()
      by (just s) q e = subst (λ ρ → number-of m SB ρ ≡ just k) (is-row (there s ! left s) e) (trans (cong (λ θ → numbered (before m SB θ)) (aged-row m (bits s)))
          (at-most (passing m bs (row m (bits s))) (apart (row m (bits s))) (trans (blocks r) (having-passing m bs (bits s)))))
        where
        r = pick-right m SB k s q
        b = fst (before m SB (bits s))
        is-row : (o : Maybe (Weighed X)) → labelled m s o ≡ just (ρ , x) → row m (bits s) ≡ ρ
        is-row (just _) e = cong fst (same-just e)
        first-one : (a j : Nat) → (j < 1) ≡ true → a + j ≡ a
        first-one zero    zero e = refl
        first-one (suc a) zero e = cong suc (first-one a zero e)
        at-most : (xs : List X) → At-most-one xs → there s ≡ map single xs → numbered (before m SB (bits s)) ≡ just k
        at-most []       _ h = ⊥-elim (true≢false (trans (sym (inside r)) (cong (λ ys → left s < weight ys) h)))
        at-most (y ∷ []) _ h = trans (cong (λ ys → numbered (b , ys)) (trans (before-has m SB (bits s)) (trans (sym (blocks r)) h)))
          (cong just (trans (sym (first-one b (left s) (trans (sym (cong (λ ys → left s < weight ys) h)) (inside r)))) (number r)))

    -- The rows are those that have a block, each once and in the order of the request.
    has-block : Bits m → Bool
    has-block ρ = some (passing m bs ρ)

    rows-are : map fst (successes m bs) ≡ select has-block (rows m)
    rows-are = trans (map-each fst found-at (rows m)) (all (rows m))
      where
      one-row : (ρ : Bits m) (xs : List X) → At-most-one xs → (ρs : List (Bits m)) → map fst (map (ρ ,_) xs) ++ ρs ≡ keep-if (some xs) ρ ρs
      one-row ρ []       _ ρs = refl
      one-row ρ (x ∷ []) _ ρs = refl
      all : (ρs : List (Bits m)) → each ρs (λ ρ → map fst (found-at ρ)) ≡ select has-block ρs
      all []       = refl
      all (ρ ∷ ρs) = trans (cong (map fst (found-at ρ) ++_) (all ρs)) (one-row ρ (passing m bs ρ) (apart ρ) (select has-block ρs))

------------------------------------------------------------------------
-- 4. One assignment through a plan, with fuel

private
  if-won : Bool → A → Kind A
  if-won true  v = won v
  if-won false v = lost

  if-enough : Bool → Kind A → Kind A
  if-enough true  k = k
  if-enough false k = halted

  fate-test : (α : ID → Bool) (f : Nat) (ε : Decisions) (n : Nat) (gs : Guards n) (ρ : Bits n) (v : A) → snd (fate α f ε (test n gs ρ (ret v))) ≡ if-won (satisfies n gs ρ) v
  fate-test α f ε n []       ρ v = refl
  fate-test α f ε n (g ∷ gs) ρ v with check n ρ g
  ... | true  = fate-test α f ε n gs ρ v
  ... | false = refl

  -- A word of draws takes the fuel that it needs, or halts.
  fate-draw : (α : ID → Bool) (n : Nat) (ks : Keys n) (k : Bits n → Tree A) (κ : Bits n → Kind A) → ((ρ : Bits n) (f : Nat) (ε : Decisions) → snd (fate α f ε (k ρ)) ≡ κ ρ)
            → (f : Nat) (ε : Decisions) → Respects α ε → snd (fate α f ε (draw n ks k)) ≡ if-enough (within (need n ε ks) f) (κ (draws n α ks))
  fate-draw α zero    _        k κ e f ε h = e tt f ε
  fate-draw {A} α (suc n) (i , is) k κ e f ε h = go (decided i ε) refl f
    where
    κ′ : Kind A
    κ′ = κ (α i , draws n α is)
    deeper : (b : Bool) (f : Nat) (ζ : Decisions) → Respects α ζ → α i ≡ b → snd (fate α f ζ (draw n is λ ρ → k (b , ρ))) ≡ if-enough (within (need n ζ is) f) κ′
    deeper b f ζ r q = trans (fate-draw α n is (λ ρ → k (b , ρ)) (λ ρ → κ (b , ρ)) (λ ρ → e (b , ρ)) f ζ r) (cong (λ b → if-enough (within (need n ζ is) f) (κ (b , draws n α is))) (sym q))
    price : (b : Bool) → need n ((i , b) ∷ ε) is ≡ length (open-keys n (λ j → sameID j i || shut ε j) is)
    price b = cong length (open-keys-cong n _ _ (shut-more i b ε) is)
    go : (c : Maybe Bool) → decided i ε ≡ c → (f : Nat)
       → snd (fateC α c f ε i (draw n is λ ρ → k (false , ρ)) (draw n is λ ρ → k (true , ρ))) ≡ if-enough (within (length (open-keysC (known c) n (shut ε) i is)) f) κ′
    go (just false) u f       = deeper false f ε h (h i false u)
    go (just true)  u f       = deeper true f ε h (h i true u)
    go nothing      u zero    = refl
    go nothing      u (suc f) = by (α i) refl
      where
      by : (b : Bool) → α i ≡ b → snd (side b (fate α f ((i , false) ∷ ε) (draw n is λ ρ → k (false , ρ))) (fate α f ((i , true) ∷ ε) (draw n is λ ρ → k (true , ρ))))
         ≡ if-enough (within (length (open-keys n (λ j → sameID j i || shut ε j) is)) f) κ′
      by false q = trans (deeper false f _ (respects-more α ε i false q h) q) (cong (λ a → if-enough (within a f) κ′) (price false))
      by true  q = trans (deeper true f _ (respects-more α ε i true q h) q) (cong (λ a → if-enough (within a f) κ′) (price true))

------------------------------------------------------------------------
-- 5. The blocks of a plan

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) where

  private
    α : Bits m → ID → Bool
    α ρ = assigned m ws δ ρ

    passing-++ : (bs cs : List (Block m X)) (ρ : Bits m) → passing m (bs ++ cs) ρ ≡ passing m bs ρ ++ passing m cs ρ
    passing-++ []              cs ρ = refl
    passing-++ ((gs , x) ∷ bs) cs ρ = trans (cong (put-if (satisfies m gs ρ) x) (passing-++ bs cs ρ)) (by (satisfies m gs ρ))
      where
      by : (b : Bool) → put-if b x (passing m bs ρ ++ passing m cs ρ) ≡ put-if b x (passing m bs ρ) ++ passing m cs ρ
      by true  = refl
      by false = refl

    only-if : Bool → List X → List X
    only-if true  xs = xs
    only-if false xs = []

    only-put : (a b : Bool) (x : X) (xs : List X) → put-if (a && b) x (only-if a xs) ≡ only-if a (put-if b x xs)
    only-put true  b x xs = refl
    only-put false b x xs = refl

    -- One more condition in front of each block
    passing-more : (more : Bits m → Bool) (add : Block m X → Block m X) → ((c : Block m X) (ρ : Bits m) → satisfies m (fst (add c)) ρ ≡ (more ρ && satisfies m (fst c) ρ)) → ((c : Block m X) → snd (add c) ≡ snd c)
                 → (bs : List (Block m X)) (ρ : Bits m) → passing m (map add bs) ρ ≡ only-if (more ρ) (passing m bs ρ)
    passing-more more add s l []       ρ = by (more ρ)
      where
      by : (b : Bool) → [] ≡ only-if b []
      by true  = refl
      by false = refl
    passing-more more add s l (c ∷ bs) ρ = trans (two (λ b (x , xs) → put-if b x xs) (s c ρ) (two _,_ (l c) (passing-more more add s l bs ρ))) (only-put (more ρ) (satisfies m (fst c) ρ) (snd c) (passing m bs ρ))

    side-of : (i : ID) (b : Bool) (bs : List (Block m (Bits m → A))) (ρ : Bits m) → passing m (map (under m ws δ i b) bs) ρ ≡ only-if (same-bit (α ρ i) b) (passing m bs ρ)
    side-of i b = passing-more (λ ρ → same-bit (α ρ i) b) (under m ws δ i b) (λ c ρ → cong (λ a → same-bit a b && satisfies m (fst c) ρ) (place-value m ws δ ρ i)) (λ c → refl)

  -- What the row's blocks return is what its own path returns, with this fuel.
  through : (ρ : Bits m) (f : Nat) (ε : Decisions) (p : Plan A) → Respects (α ρ) ε → map (λ g → g ρ) (passing m (funded m ws δ f ε p) ρ) ≡ returned (snd (fate (α ρ) f ε (tree p)))
  through ρ f ε (block n ks gs g) h = trans (by (within (need n ε ks) f)) (cong returned (sym (fate-draw (α ρ) n ks (λ β → test n gs β (ret (g β))) (λ β → if-won (satisfies n gs β) (g β)) (λ β f ε → fate-test (α ρ) f ε n gs β (g β)) f ε h)))
    where
    β = draws n (α ρ) ks
    inner : (b : Bool) → map (λ g → g ρ) (put-if b (λ ρ → g (draws n (α ρ) ks)) []) ≡ returned (if-won b (g β))
    inner true  = refl
    inner false = refl
    by : (c : Bool) → map (λ g → g ρ) (passing m (if-paid c (carried m ws δ n ks gs , λ ρ → g (draws n (α ρ) ks))) ρ) ≡ returned (if-enough c (if-won (satisfies n gs β) (g β)))
    by true  = trans (cong (λ b → map (λ g → g ρ) (put-if b (λ ρ → g (draws n (α ρ) ks)) [])) (carried-right m ws δ n ks gs ρ)) (inner (satisfies n gs β))
    by false = refl
  through ρ f ε (split i p q) h = go (decided i ε) refl f
    where
    go : (c : Maybe Bool) → decided i ε ≡ c → (f : Nat) → map (λ g → g ρ) (passing m (fundedC m ws δ c f ε i p q) ρ) ≡ returned (snd (fateC (α ρ) c f ε i (tree p) (tree q)))
    go (just false) u f       = through ρ f ε p h
    go (just true)  u f       = through ρ f ε q h
    go nothing      u zero    = refl
    go nothing      u (suc f) = trans (cong (map (λ g → g ρ)) (trans (passing-++ (map (under m ws δ i false) P) (map (under m ws δ i true) Q) ρ) (two _++_ (side-of i false P ρ) (side-of i true Q ρ)))) (by (α ρ i) refl)
      where
      P = funded m ws δ f ((i , false) ∷ ε) p
      Q = funded m ws δ f ((i , true) ∷ ε) q
      nil : (xs : List (Bits m → A)) → xs ++ [] ≡ xs
      nil []       = refl
      nil (x ∷ xs) = cong (x ∷_) (nil xs)
      by : (b : Bool) → α ρ i ≡ b → map (λ g → g ρ) (only-if (same-bit b false) (passing m P ρ) ++ only-if (same-bit b true) (passing m Q ρ))
         ≡ returned (snd (side b (fate (α ρ) f ((i , false) ∷ ε) (tree p)) (fate (α ρ) f ((i , true) ∷ ε) (tree q))))
      by false e = trans (cong (map (λ g → g ρ)) (nil (passing m P ρ))) (through ρ f ((i , false) ∷ ε) p (respects-more (α ρ) ε i false e h))
      by true  e = through ρ f ((i , true) ∷ ε) q (respects-more (α ρ) ε i true e h)

  module _ (f : Nat) (p : Plan A) where

    private
      BS = blocks-of m ws δ f p

      told-first : (ρ : Bits m) → passing m BS ρ ≡ only-if (consistent m δ ws ρ) (passing m (funded m ws δ f δ p) ρ)
      told-first = passing-more (consistent m δ ws) (consistent-block m ws δ) (λ c ρ → trans (satisfies-++ m (told m δ ws) (fst c) ρ) (cong (_&& satisfies m (fst c) ρ) (told-right m δ ws ρ))) (λ c → refl) (funded m ws δ f δ p)

      -- A row that agrees with the earlier decisions and with itself
      respects : (ρ : Bits m) → consistent m δ ws ρ ≡ true → Respects (α ρ) δ
      respects ρ e = assigned-respects m ws δ ρ (is-consistent ρ e)
        where
        is-consistent : (ρ : Bits m) → consistent m δ ws ρ ≡ true → Consistent-row m δ ws ρ
        is-consistent ρ e = to (fitting-once m δ ws ρ) (kept ρ e)
          where
          open import CA14C.Paths using (rows-in ; select-in)
          kept : (ρ : Bits m) → consistent m δ ws ρ ≡ true → ρ ∈ select (consistent m δ ws) (rows m)
          kept ρ e = from (select-in (consistent m δ ws) (rows m) ρ) (from (rows-in m ρ) tt , e)

      at-most : (k : Kind A) (xs : List (Bits m → A)) (ρ : Bits m) → map (λ g → g ρ) xs ≡ returned k → At-most-one xs
      at-most k       []           ρ e = tt
      at-most k       (x ∷ [])     ρ e = tt
      at-most lost    (x ∷ y ∷ xs) ρ ()
      at-most halted  (x ∷ y ∷ xs) ρ ()
      at-most (won v) (x ∷ y ∷ xs) ρ e = longer (cong size e)
        where
        longer : {a : Nat} → suc (suc a) ≡ 1 → ⊥
        longer ()

    -- No row has two blocks of a plan, whatever the request names.
    plan-apart : Apart m BS
    plan-apart ρ = subst At-most-one (sym (told-first ρ)) (by (consistent m δ ws ρ) refl)
      where
      by : (b : Bool) → consistent m δ ws ρ ≡ b → At-most-one (only-if b (passing m (funded m ws δ f δ p) ρ))
      by true  e = at-most _ _ ρ (through ρ f δ p (respects ρ e))
      by false e = tt

    without-route : Won m A → Bits m × A
    without-route (ρ , r , v) = ρ , v

    -- CA25F's list of the search's successes: the same rows and results in the same order
    same-successes : map (result-of m ws δ) (successes m BS) ≡ map without-route (searched-successes m ws f δ (tree p))
    same-successes = trans (map-each (result-of m ws δ) (λ ρ → map (ρ ,_) (passing m BS ρ)) (rows m)) (trans (each-same _ _ one-row (rows m)) (trans (filtered (rows m))
      (trans (cong (λ ρs → each ρs own) (sym (unguarded m δ ws))) (sym (trans (map-each without-route won-row (map (own-place m ws f δ (tree p)) (assignments m ws δ))) (trans (each-map (own-place m ws f δ (tree p)) _ (assignments m ws δ)) (each-same _ _ (λ ρ → won-one ρ (fate (α ρ) f δ (tree p))) (assignments m ws δ))))))))
      where
      own : Bits m → List (Bits m × A)
      own ρ = map (ρ ,_) (returned (snd (fate (α ρ) f δ (tree p))))
      won-one : (ρ : Bits m) (e : End A) → map without-route (won-row (ρ , e)) ≡ map (ρ ,_) (returned (snd e))
      won-one ρ (r , won v)  = refl
      won-one ρ (r , lost)   = refl
      won-one ρ (r , halted) = refl
      one-row : (ρ : Bits m) → map (result-of m ws δ) (map (ρ ,_) (passing m BS ρ)) ≡ only-if (consistent m δ ws ρ) (own ρ)
      one-row ρ = trans (cong (λ xs → map (result-of m ws δ) (map (ρ ,_) xs)) (told-first ρ)) (by (consistent m δ ws ρ) refl)
        where
        by : (b : Bool) → consistent m δ ws ρ ≡ b → map (result-of m ws δ) (map (ρ ,_) (only-if b (passing m (funded m ws δ f δ p) ρ))) ≡ only-if b (own ρ)
        by true  e = trans (map-map (result-of m ws δ) (ρ ,_) P) (trans (sym (map-map (ρ ,_) (λ g → g ρ) P)) (cong (map (ρ ,_)) (through ρ f δ p (respects ρ e))))
          where P = passing m (funded m ws δ f δ p) ρ
        by false e = refl
      filtered : (ρs : List (Bits m)) → each ρs (λ ρ → only-if (consistent m δ ws ρ) (own ρ)) ≡ each (select (consistent m δ ws) ρs) own
      filtered []       = refl
      filtered (ρ ∷ ρs) = by (consistent m δ ws ρ)
        where
        by : (b : Bool) → only-if b (own ρ) ++ each ρs (λ ρ → only-if (consistent m δ ws ρ) (own ρ)) ≡ each (keep-if b ρ (select (consistent m δ ws) ρs)) own
        by true  = cong (own ρ ++_) (filtered ρs)
        by false = filtered ρs

    -- So a number gives the row and result of the same number in that list. CA25F's program
    -- finds them, too, if the request covers the plan.
    as-in-search : (k : Nat) → mapped (result-of m ws δ) (chosen m (solved-blocks m BS) k) ≡ mapped without-route (searched-successes m ws f δ (tree p) ! k)
    as-in-search k = trans (cong (mapped (result-of m ws δ)) (chosen-is m BS k)) (trans (sym (!-map _ (successes m BS) k)) (trans (cong (_! k) same-successes) (!-map _ (searched-successes m ws f δ (tree p)) k)))

    as-CA25F : Covers m ws δ (tree p) → (k : Nat) → mapped (result-of m ws δ) (chosen m (solved-blocks m BS) k) ≡ mapped without-route (selected m ws f δ (tree p) k)
    as-CA25F c k = trans (as-in-search k) (cong (mapped without-route) (sym (exact m ws f δ (tree p) c k)))
