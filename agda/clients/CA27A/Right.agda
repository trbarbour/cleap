{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27A, the theorem. With fuel one, the budget `k` and the query `late 1 l 2`, for
-- `k` and `l` at least 1:
--
--   l + 2 = 2k   CA19F knows "cut", and the shorter list knows nothing
--   l + 2 < 2k   neither knows the status
--   l + 2 > 2k   both know "cut"
--
-- With `k = 1` the first line asks for `l = 0`. That number has no choice, so it is not in
-- the family. The settled outcome is always "cut", without an answer.
module CA27A.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (run; Verdict)
open import CA13H.Language renaming (Var to Unknown)
open import CA13H.Query using (run)
open import CA13H.Store using (Store)
open import CA15E.Prune hiding (it-is)
import CA15E.Prune as Prune
open import CA15E.Sound using (Each)
open import CA18B.Hints using (size; key; unknown-of; atoms; impossible; items)
open import CA18B.Justified using (Known-key)
open import CA19F.Package using (tree)
import CA19F.Package as Draws
import CA19F.Right as DrawsRight
open import CA19F.Program using (Point; keys-of; keysᴱ)
open import CA20F.Judge using (Verdict; Why; no-evidence; too-little-fuel; it-is; unknown; judge; ends; all-end; says; why)
open import CA20F.Support using (support; read)
open import CA20F.Use using (Evidence; none; all-draws; the-sum's; priced; report-with)
import CA20F.Use as Short
import CA20F.Right as ShortRight
open import CA22L.Cost using (Once; distinct-once)
open import CA25A.Controls using (given; x₀; y₀)
open import CA25A.Queries using (late-offer)
open import CA25A.Twins using (count-of; places)
open import CA27A.Family
open import CA27A.Steps
open import CA27A.Walk

------------------------------------------------------------------------
-- 1. Lengths

private
  less-none : (a k : Nat) → a ≤ k → less a k ≡ 0
  less-none zero    zero    _ = refl
  less-none zero    (suc k) _ = refl
  less-none (suc a) (suc k) h = less-none a k h

  less-all : (k r : Nat) → less (k + r) k ≡ r
  less-all zero    r = refl
  less-all (suc k) r = less-all k r

  plus-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  plus-suc zero    b = refl
  plus-suc (suc a) b = cong suc (plus-suc a b)

  plus-one : (a : Nat) → a + 1 ≡ suc a
  plus-one zero    = refl
  plus-one (suc a) = cong suc (plus-one a)

  -- Three ways to put the same sum
  swap : (q k r : Nat) → q + (k + r) ≡ k + (q + r)
  swap zero    k r = refl
  swap (suc q) k r = trans (cong suc (swap q k r)) (sym (plus-suc k (q + r)))

  add-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  add-assoc zero    b c = refl
  add-assoc (suc a) b c = cong suc (add-assoc a b c)

  above : (q r : Nat) → r ≤ q + r
  above zero    r = ≤-refl r
  above (suc q) r = one-on r (q + r) (above q r)

  below : (k d : Nat) → k ≤ k + d
  below zero    d = tt
  below (suc k) d = below k d

  cancel : (k a b : Nat) → k + a ≤ k + b → a ≤ b
  cancel zero    a b h = h
  cancel (suc k) a b h = cancel k a b h

  up-to : (a b : Nat) → a ≤ b → Σ Nat λ d → b ≡ a + d
  up-to zero    b       _ = b , refl
  up-to (suc a) (suc b) h = let d , e = up-to a b h in d , cong suc e

  one-of : (f k : Nat) → (f ≤ k) ⊎ Σ Nat λ r → f ≡ k + r
  one-of zero    k       = inl tt
  one-of (suc f) zero    = inr (suc f , refl)
  one-of (suc f) (suc k) = later (one-of f k)
    where
    later : (f ≤ k) ⊎ (Σ Nat λ r → f ≡ k + r) → (suc f ≤ suc k) ⊎ Σ Nat λ r → suc f ≡ suc k + r
    later (inl h)       = inl h
    later (inr (r , e)) = inr (r , cong suc e)

-- What is unread when the last check comes, for a hint of `f` constraints
unread-small : (f k′ : Nat) → f ≤ suc k′ → (unread₁ f (suc k′) ≡ 0) × (unread f (suc k′) ≡ 0)
unread-small f k′ h = e , trans (cong (λ r → less (less (r + 1) (suc k′) + f) (suc k′)) e)
                             (trans (cong (λ q → less (q + f) (suc k′)) (less-none 0 k′ tt)) (less-none f (suc k′) h))
  where e = less-none f (suc k′) h

unread-middle : (k r : Nat) → suc r ≤ k → (unread₁ (k + r) k ≡ r) × (unread (k + r) k ≡ r)
unread-middle k r h = e , trans (cong (λ q → less (less (q + 1) k + (k + r)) k) e)
                            (trans (cong (λ q → less (q + (k + r)) k) (trans (cong (λ s → less s k) (plus-one r)) (less-none (suc r) k h))) (less-all k r))
  where e = less-all k r

unread-large : (k r : Nat) → k ≤ r → k ≤ unread (k + r) k
unread-large k r h = let q = less (unread₁ (k + r) k + 1) k in
  subst (k ≤_) (sym (trans (cong (λ s → less s k) (swap q k r)) (less-all k (q + r)))) (≤-trans′ k r (q + r) h (above q r))
  where
  ≤-trans′ : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans′ zero    b       c       _ _ = tt
  ≤-trans′ (suc a) (suc b) (suc c) p q = ≤-trans′ a b c p q

------------------------------------------------------------------------
-- 2. Both lists have the keys of the hints.

private
  member : (ks : List ID) (i : ID) → i ∈ ks → Known-key ks i
  member (j ∷ ks) i (inl e) = inl tt , e
  member (j ∷ ks) i (inr m) = let x , e = member ks i m in inr x , e

  zeros-in : (ks : List ID) (n : Nat) → y₀ ∈ ks → ((i : ID) → i ∈ from x₀ n → i ∈ ks) → Each (λ f → Known-key ks (fst f)) (zeros n)
  zeros-in ks n y x = member ks y₀ y , each n x₀ x
    where
    each : (n : Nat) (i : ID) → ((j : ID) → j ∈ from i n → j ∈ ks) → Each (λ f → Known-key ks (fst f)) (ones i n ++ [])
    each zero    i h = tt
    each (suc n) i h = member ks i (h i (inl refl)) , each n (next i) λ j m → h j (inr m)

  in-draws : (n : Nat) → Each (λ f → Known-key (all-keys n) (fst f)) (zeros n)
  in-draws n = zeros-in (all-keys n) n (∈-++ʳ (from x₀ n) (inl refl)) λ i m → ∈-++ˡ (from x₀ n) m

  in-sum : (n : Nat) → Each (λ f → Known-key (sum-keys n) (fst f)) (zeros n)
  in-sum n = zeros-in (sum-keys n) n (inl refl) λ i m → inr (∈-++ˡ (from x₀ n) m)

  once-draws : (n : Nat) → Once (all-keys n)
  once-draws n = subst Once (draws-list n) (distinct-once (keysᴱ (Point.scope (at-guard n)) (Point.numbers (at-guard n))))

  once-sum : (n : Nat) → Once (sum-keys n)
  once-sum n = subst Once (sum's-list n) (distinct-once (read (Point.numbers (at-guard n)) (items (Point.sum (at-guard n)))))

module By-draws (n k′ : Nat) = Led-by-x (from (next x₀) n ++ (y₀ ∷ [])) (once-draws (suc n)) n (in-draws (suc n)) k′
module By-sum   (n k′ : Nat) = Led-by-y (from x₀ (suc n) ++ []) (once-sum (suc n)) n (in-sum (suc n)) k′

------------------------------------------------------------------------
-- 3. The two verdicts, from the walks

-- Nothing is known, for the reason that belongs to the evidence.
reason : Evidence → Why
reason none      = no-evidence
reason all-draws = too-little-fuel
reason the-sum's = too-little-fuel

knows-nothing : Evidence → Verdict
knows-nothing v = unknown (reason v)

private
  P : Nat → Point
  P n = at-guard (suc n)

  A = Nat × Nat

  -- With `y₀` decided the first key of `x` is open, and no fuel is left.
  Open₀ : List ID → Set
  Open₀ js = (b : Bool) → at-most (opens (size js) (key js) ((y₀ , b) ∷ [])) 0 ≡ false

  open-draws : (n : Nat) → Open₀ (all-keys (suc n))
  open-draws n b = refl

  open-sum : (n : Nat) → Open₀ (sum-keys (suc n))
  open-sum n b = refl

  Evident : Nat → Evidence → Set
  Evident n v = (N : Nat) (us : List (Skip N A)) (b : Bool) (ps : List (Nat × Decisions)) → places us ≡ (0 , (y₀ , b) ∷ []) ∷ ps → all-end (priced v (P n)) us ≡ false

  -- So no evidence helps.
  no-evidence-helps : (n : Nat) (v : Evidence) → Evident n v
  no-evidence-helps n v N (skip m δ h ∷ us) b ps e = cong (_&& all-end (priced v (P n)) us) (by v)
    where
    fuel-is : m ≡ 0
    fuel-is = cong (λ { ((f , _) ∷ _) → f ; [] → 0 }) e
    after-is : δ ≡ (y₀ , b) ∷ []
    after-is = cong (λ { ((_ , δ) ∷ _) → δ ; [] → δ }) e
    count : (js : List ID) → Open₀ js → at-most (opens (size js) (key js) δ) m ≡ false
    count js o = trans (cong (λ δ → at-most (opens (size js) (key js) δ) m) after-is) (trans (cong (at-most (opens (size js) (key js) ((y₀ , b) ∷ []))) fuel-is) (o b))
    by : (v : Evidence) → ends (priced v (P n)) (skip m δ h) ≡ false
    by none      = refl
    by all-draws = count (keys-of (P n)) (subst Open₀ (sym (draws-list (suc n))) (open-draws n))
    by the-sum's = count (support (P n)) (subst Open₀ (sym (sum's-list (suc n))) (open-sum n))

  -- The same for CA19F's own test
  no-ample : (n k N : Nat) (key : Unknown N → ID) → at-most (opens N key ((y₀ , false) ∷ [])) 0 ≡ false
           → (us : List (Skip N A)) (ps : List (Nat × Decisions)) → places us ≡ (0 , (y₀ , false) ∷ []) ∷ ps → all-ample N key k us ≡ false
  no-ample n k N key o (skip m δ h ∷ us) ps e = cong (_&& all-ample N key k us)
    (trans (cong (λ δ → at-most (opens N key δ) m) (cong (λ { ((_ , δ) ∷ _) → δ ; [] → δ }) e))
      (trans (cong (at-most (opens N key ((y₀ , false) ∷ []))) (cong (λ { ((f , _) ∷ _) → f ; [] → 0 }) e)) o))

  why-is : (n : Nat) (v : Evidence) → why (priced v (P n)) ≡ reason v
  why-is n none      = refl
  why-is n all-draws = refl
  why-is n the-sum's = refl

  -- What each user says of a report
  CA19F-says : (n k : Nat) → List ID → Told
  CA19F-says n k ks = status-known (size ks) (key ks) k (report-with k 1 ks 1 (P n))

  short-says : (n k : Nat) → Evidence → List ID → Verdict
  short-says n k v ks = judge (priced v (P n)) (report-with k 1 ks 1 (P n))

module _ (n k′ : Nat) where

  private
    k = suc k′
    f = suc (suc n)
    module D = By-draws n k′
    module S = By-sum n k′

    D-first : count-of D.debt₁ ≡ unread₁ f k
    D-first = D.count₁
    S-first : count-of S.debt₁ ≡ unread₁ f k
    S-first = S.count₁

    draws-know : CA19F-says n k (all-keys (suc n)) ≡ snd (Draws.ask-quick k 1 late-offer [] (given 1 (suc n) 2))
    draws-know = cong (CA19F-says n k) (sym (draws-list (suc n)))
    short-knows : (v : Evidence) → short-says n k v (sum-keys (suc n)) ≡ snd (Short.ask-quick k 1 v late-offer [] (given 1 (suc n) 2))
    short-knows v = cong (short-says n k v) (sym (sum's-list (suc n)))

  CA19F-tells : Told → Set
  CA19F-tells t = snd (Draws.ask-quick k 1 late-offer [] (given 1 (suc n) 2)) ≡ t

  the-short-list-tells : (Evidence → Verdict) → Set
  the-short-list-tells w = (v : Evidence) → snd (Short.ask-quick k 1 v late-offer [] (given 1 (suc n) 2)) ≡ w v


  -- 3.1 The last check decides, for each list.
  draws-cut : k ≤ suc (unread f k) → CA19F-tells (Prune.it-is cut)
  draws-cut h = trans (sym draws-know) (cong (λ w → tells w (all-ample (size (all-keys (suc n))) (key (all-keys (suc n))) k (skipped D.the-report)))
    (D.walks-in (D.Only.goes-on (D.last-passes (subst (λ g → k ≤ suc g) (sym D.count₃) h)))))

  draws-unknown : suc (suc (unread f k)) ≤ k → suc (unread₁ f k) ≤ k → CA19F-tells not-known
  draws-unknown h l = trans (sym draws-know) (two (walked-is E) (no-ample n k _ (key (all-keys (suc n))) (open-draws n false) (skipped D.the-report) _ (skipped-at E)))
    where
    E = D.skips-both (fst (D.last-refutes (subst (λ g → suc (suc g) ≤ k) (sym D.count₃) h))) (subst (λ r → suc r ≤ k) (sym D-first) l)
    two : {w : Status} {b : Bool} → w ≡ exhausted → b ≡ false → tells w b ≡ not-known
    two refl refl = refl

  short-cut : k ≤ unread f k → the-short-list-tells (λ _ → it-is cut)
  short-cut h v = trans (sym (short-knows v)) (cong (λ w → says {S.N} {A} w (all-end (priced v (P n)) (skipped S.the-report)) (why (priced v (P n))))
    (S.walks-in (S.Only.goes-on (S.last-passes (subst (k ≤_) (sym S.count₃) h)))))

  short-unknown : suc (unread f k) ≤ k → suc (unread₁ f k) ≤ k → the-short-list-tells knows-nothing
  short-unknown h l v = trans (sym (short-knows v)) (two (walked-is E) (no-evidence-helps n v S.N (skipped S.the-report) false _ (skipped-at E)) (why-is n v))
    where
    E = S.skips-both (fst (S.last-refutes (subst (λ g → suc g ≤ k) (sym S.count₃) h))) (subst (λ r → suc r ≤ k) (sym S-first) l)
    two : {w : Status} {b : Bool} {x y : Why} → w ≡ exhausted → b ≡ false → x ≡ y → says {S.N} {A} w b x ≡ unknown y
    two refl refl refl = refl

------------------------------------------------------------------------
-- 4. The theorem. `l` and `k` are the length and the budget, each with one taken off.

-- `l + 2 = 2k`
Critical : (l k : Nat) → Set
Critical l k = suc (suc l) ≡ k + k

record Parts (n k′ : Nat) : Set where
  constructor parts
  field
    CA19F-knows : CA19F-tells n k′ (Prune.it-is cut)
    short-loses : the-short-list-tells n k′ knows-nothing

-- Then `k - 1` constraints are unread after the first check, and again before the last.
left-over : (n k′ : Nat) → Critical (suc n) (suc k′) → (unread₁ (suc (suc n)) (suc k′) ≡ k′) × (unread (suc (suc n)) (suc k′) ≡ k′)
left-over n k′ e = trans (cong (λ f → unread₁ f (suc k′)) f-is) (fst m) , trans (cong (λ f → unread f (suc k′)) f-is) (snd m)
  where
  f-is : suc (suc n) ≡ suc k′ + k′
  f-is = cong (λ { (suc a) → a ; zero → zero }) (trans e (plus-suc (suc k′) k′))
  m = unread-middle (suc k′) k′ (≤-refl k′)

critical : (n k′ : Nat) → Critical (suc n) (suc k′) → Parts n k′
critical n k′ e = let r , u = left-over n k′ e in parts
  (draws-cut n k′ (subst (λ g → suc k′ ≤ suc g) (sym u) (≤-refl k′)))
  (short-unknown n k′ (subst (λ g → suc g ≤ suc k′) (sym u) (≤-refl k′)) (subst (λ r → suc r ≤ suc k′) (sym r) (≤-refl k′)))

-- Where the two walks part: the last check, after `y₀ = 0`. Both solvers owe the last
-- `k - 1` bits of `x`, in the same order, and then a contradiction about their own first
-- key. Both look at `k` constraints, so at its first half and no further. For the shorter
-- list the first half contradicts `y₀ = 0`. For CA19F it says what the hint says of `x₀`.
record Parting (n k′ : Nat) : Set where
  constructor parting
  private
    module D = By-draws n k′
    module S = By-sum n k′
    k = suc k′
    left-bits : (ks : List ID) → Problem (size ks)
    left-bits ks = atoms ks (ones (skips k′ x₀) k′ ++ [])
  field
    draws-owe   : owed D.s₃ ≡ left-bits (all-keys (suc n))
    sum-owes    : owed S.s₃ ≡ left-bits (sum-keys (suc n))
    draws-look  : looks D.N k (store D.s₃) (owed D.s₃ ++ impossible D.N) ≡ k
    sum-looks   : looks S.N k (store S.s₃) (owed S.s₃ ++ impossible S.N) ≡ k
    draws-go-on : Σ (Store D.N) λ σ → check D.N k D.s₃ (impossible D.N) ≡ open-as (known σ (inl tt is false ∷ []))
    sum-refutes : check S.N k S.s₃ (impossible S.N) ≡ refuted

where-they-part : (n k′ : Nat) → Critical (suc n) (suc k′) → Parting n k′
where-they-part n k′ e = parting
  (trans (D.State.owes DS) (D.debt₃-is (few D.count₁) k′ sum-is)) (trans (S.State.owes SS) (S.debt₃-is (few S.count₁) k′ sum-is))
  (snd D-last) (trans (snd S-last) (cong suc Sg)) (fst D-last) (fst S-last)
  where
  module D = By-draws n k′
  module S = By-sum n k′
  DS = snd (snd D.third-check)
  SS = snd (snd S.third-check)
  sum-is : k′ + k′ ≡ suc n
  sum-is = sym (cong (λ { (suc (suc a)) → a ; _ → zero }) (trans e (cong suc (plus-suc k′ k′))))
  few : {a : Nat} → a ≡ unread₁ (suc (suc n)) (suc k′) → suc a ≤ suc k′
  few c = subst (λ a → a ≤ k′) (sym (trans c (fst (left-over n k′ e)))) (≤-refl k′)
  Dg = trans D.count₃ (snd (left-over n k′ e))
  Sg = trans S.count₃ (snd (left-over n k′ e))
  D-last = D.last-ends-there Dg
  S-last = S.last-refutes (subst (λ g → suc g ≤ suc k′) (sym Sg) (≤-refl k′))

-- Shorter: neither knows the status.
shorter : (n k′ : Nat) → suc (suc (suc (suc n))) ≤ suc k′ + suc k′ → CA19F-tells n k′ not-known × the-short-list-tells n k′ knows-nothing
shorter n k′ h = by (one-of f k)
  where
  f = suc (suc n)
  k = suc k′
  less-one : (a b : Nat) → suc a ≤ b → a ≤ b
  less-one zero    b       _ = tt
  less-one (suc a) (suc b) h = less-one a b h
  given-by : (r u : Nat) → unread₁ f k ≡ r → unread f k ≡ u → suc (suc u) ≤ k → suc r ≤ k → CA19F-tells n k′ not-known × the-short-list-tells n k′ knows-nothing
  given-by r u er eu hu hr = draws-unknown n k′ (subst (λ u → suc (suc u) ≤ k) (sym eu) hu) l , short-unknown n k′ (subst (λ u → suc u ≤ k) (sym eu) (less-one (suc u) k hu)) l
    where l = subst (λ r → suc r ≤ k) (sym er) hr
  two≤ : (n k : Nat) → suc (suc n) ≤ k → 2 ≤ k
  two≤ n (suc (suc k)) _ = tt
  by : (f ≤ k) ⊎ (Σ Nat λ r → f ≡ k + r) → _
  by (inl s)       = let er , eu = unread-small f k′ s in given-by 0 0 er eu (two≤ n k s) tt
  by (inr (r , e)) = given-by r r (trans (cong (λ f → unread₁ f k) e) (fst m)) (trans (cong (λ f → unread f k) e) (snd m)) two (less-one (suc r) k two)
    where
    two : suc (suc r) ≤ k
    two = cancel k (suc (suc r)) k (subst (_≤ k + k) (trans (cong (λ f → suc (suc f)) e) (sym (trans (plus-suc k (suc r)) (cong suc (plus-suc k r))))) h)
    m = unread-middle k r (less-one (suc r) k two)

-- Longer: both walk into `x`, and both know the status.
longer : (n k′ : Nat) → suc k′ + suc k′ ≤ suc (suc n) → CA19F-tells n k′ (Prune.it-is cut) × the-short-list-tells n k′ (λ _ → it-is cut)
longer n k′ h = draws-cut n k′ (one-on k (unread f k) g) , short-cut n k′ g
  where
  f = suc (suc n)
  k = suc k′
  over = up-to (k + k) f h
  g : k ≤ unread f k
  g = subst (λ f → k ≤ unread f k) (sym (trans (snd over) (add-assoc k k (fst over)))) (unread-large k (k + fst over) (below k (fst over)))

-- The two verdicts are different only on the family.
only-there : (n k′ : Nat) → CA19F-tells n k′ (Prune.it-is cut) → ((v : Evidence) → snd (Short.ask-quick (suc k′) 1 v late-offer [] (given 1 (suc n) 2)) ≡ it-is cut → ⊥) → Critical (suc n) (suc k′)
only-there n k′ c no = by (place (suc (suc (suc n))) (suc k′ + suc k′))
  where
  place : (a b : Nat) → (suc a ≤ b) ⊎ (a ≡ b) ⊎ (suc b ≤ a)
  place zero    zero    = inr (inl refl)
  place zero    (suc b) = inl tt
  place (suc a) zero    = inr (inr tt)
  place (suc a) (suc b) = up (place a b)
    where
    up : (suc a ≤ b) ⊎ (a ≡ b) ⊎ (suc b ≤ a) → (suc a ≤ b) ⊎ (suc a ≡ suc b) ⊎ (suc b ≤ a)
    up (inl h)       = inl h
    up (inr (inl e)) = inr (inl (cong suc e))
    up (inr (inr h)) = inr (inr h)
  different : not-known ≡ Prune.it-is cut → ⊥
  different ()
  by : _ → Critical (suc n) (suc k′)
  by (inl h)       = ⊥-elim (different (trans (sym (fst (shorter n k′ h))) c))
  by (inr (inl e)) = e
  by (inr (inr h)) = ⊥-elim (no none (snd (longer n k′ h) none))

-- The settled outcome of every user is the ordinary search's: nothing found, and cut.
settled : (n k : Nat) (v : Evidence) → (Draws.ask k 1 late-offer [] (given 1 (suc n) 2) ≡ outcome [] cut) × (Short.ask k 1 v late-offer [] (given 1 (suc n) 2) ≡ outcome [] cut)
settled n k v = trans (DrawsRight.outcome-right k 1 late-offer [] γ) refl , trans (ShortRight.outcome-right k 1 v late-offer [] γ) refl
  where γ = given 1 (suc n) 2
