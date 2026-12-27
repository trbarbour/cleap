{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA25S, the theorems. For each answer of the runtime the count by free classes is CA23I's
-- and CA24S's. The cases are 2 to the number of free names that are left in the clauses. That is
-- never more than CA24S's 2 to the number of names.
module CA25S.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst ; to)
open import Kics.Runtime using (answers ; _≤_ ; ≤-refl ; ≤-suc)
open import CA13H.Brute using (sift ; passes ; passes-all) renaming (put to choose)
open import CA13H.Enumerate using (passes-all-⇔)
open import CA13H.Language using (Var ; Val ; Problem ; All ; _⇔_)
open import CA13H.Store using (Form ; Store ; In ; Exact ; val ; tell-all ; tell-all-exact)
open import CA15B.Count using (fill ; filled ; twice^)
open import CA15B.Link using (Keys ; Distinct)
open import CA15B.Program using (Bits ; Partial ; Extends)
open import CA15C.Finite using (size)
open import CA15D.Answer using (older ; given-part)
open import CA15D.Exact using (rest ; older-val ; split)
open import CA15D.Rows using (map ; above)
open import CA18C.Exact using (valuation ; beside ; top-part ; in-region ; form-shows ; passes-all-top)
open import CA18C.Regions using (region ; form ; on-top)
open import CA18C.Spec using (Shown ; seen-under)
open import CA18H.Lists using (total ; total-same ; size-each)
open import CA19D.Counts using (sift-each ; sift-map ; passes-lifted)
open import CA19D.Spec using (Branch ; branch ; locals ; says ; completions ; Tagged ; visible ; filtered ; lifted)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; common)
open import CA21I.Exact using (sift-sift)
open import CA23I.Cases using (Mixed ; mixed ; base ; clauses ; Found* ; Search* ; mixed-of ; runtime* ; holds-all) renaming (count to count* ; by-tag* to by-tag-before ; counted-now to counted-before)
open import CA23I.Exact using (completions* ; expanded* ; rows* ; one-count) renaming (exact to exact-before)
open import CA24S.Exact using (Once ; names-once ; group-number ; same-name-right) renaming (same-count to same-by-name)
open import CA24S.Groups using (names ; groups ; listed ; same-name ; unless-listed) renaming (count to count-by-name)
open import CA25S.Classes
open import CA25S.Free

private variable
  A B : Set

------------------------------------------------------------------------
-- Lists and tests

private
  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

  &&-swap : (a b c : Bool) → (a && (b && c)) ≡ (b && (a && c))
  &&-swap true  b     c = refl
  &&-swap false true  c = refl
  &&-swap false false c = refl

  and-true : (a b : Bool) → a ≡ true → b ≡ true → (a && b) ≡ true
  and-true true true _ _ = refl
  and-true true false _ ()
  and-true false _ ()

  passes-++ : (n : Nat) (ds es : Problem n) (θ : Val n) → passes-all n (ds ++ es) θ ≡ (passes-all n ds θ && passes-all n es θ)
  passes-++ n []       es θ = refl
  passes-++ n (d ∷ ds) es θ = trans (cong (passes n d θ &&_) (passes-++ n ds es θ)) (sym (&&-assoc (passes n d θ) (passes-all n ds θ) (passes-all n es θ)))

  sift-on : (P Q : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → P x ≡ Q x) → sift P xs ≡ sift Q xs
  sift-on P Q []       h = refl
  sift-on P Q (x ∷ xs) h = trans (cong (λ b → choose b x (sift P xs)) (h x (inl refl))) (cong (choose (Q x) x) (sift-on P Q xs λ y i → h y (inr i)))

  sift-none : (xs : List A) → sift (λ _ → false) xs ≡ []
  sift-none []       = refl
  sift-none (x ∷ xs) = sift-none xs

  above-rest : (m : Nat) {j : Nat} (v : Val j) (θ : Val (m + j)) → θ ∈ above m v → rest m j θ ≡ v
  above-rest zero    v θ       (inl e) = sym e
  above-rest zero    v θ       (inr ())
  above-rest (suc m) v (θ , b) i = go (above m v) (above-rest m v θ) i
    where
    go : (xs : List (Val (m + _))) → (θ ∈ xs → rest m _ θ ≡ v) → (θ , b) ∈ each xs (λ x → (x , false) ∷ (x , true) ∷ []) → rest m _ θ ≡ v
    go []       h ()
    go (x ∷ xs) h (inl e)       = h (inl (cong fst e))
    go (x ∷ xs) h (inr (inl e)) = h (inl (cong fst e))
    go (x ∷ xs) h (inr (inr i)) = go xs (λ i → h (inr i)) i

------------------------------------------------------------------------
-- 1. The rows of an answer are rows of its store.

private
  upward-val : (n k : Nat) (v : Val k) (ω : Val n) (f : Form n) → val (k + n) (beside n k v ω) (upward k f) ≡ val n ω f
  upward-val n zero    v       ω f = refl
  upward-val n (suc k) (v , b) ω f = trans (older-val (beside n k v ω) b (upward k f)) (upward-val n k v ω f)

  opened-in : (m : Nat) {j : Nat} (σ : Store j) (θ : Val (m + j)) → In j (rest m j θ) σ → In (m + j) θ (opened m σ)
  opened-in zero    σ θ       i = i
  opened-in (suc m) σ (θ , b) i = opened-in m σ θ i , tt

seen-in : (n k : Nat) (σ : Partial n) (s : Shown n k) (ρ : Bits n) → ρ ∈ fill n σ → In (k + n) (beside n k (seen-under n k s ρ) (valuation n ρ)) (seen n k σ s)
seen-in n zero    σ s       ρ i = snd (in-region n σ ρ) (to (filled n σ ρ) i)
seen-in n (suc k) σ (s , f) ρ i = seen-in n k σ s ρ i , sym (trans (upward-val n k (seen-under n k s ρ) (valuation n ρ) (form n f)) (form-shows n f ρ))

------------------------------------------------------------------------
-- 2. One answer

module _ (n k : Nat) (cs : Problem k) where

  private
    tag : (σ : Partial n) (m : Nat) → Val (m + (k + n)) → Tagged n k
    tag σ m θ = σ , (m , θ)

    module One (σ : Partial n) (s : Shown n k) where

      at : Bits n → Val (k + n)
      at ρ = beside n k (seen-under n k s ρ) (valuation n ρ)

      wanted : (m : Nat) → Val (m + (k + n)) → Bool
      wanted m θ = passes-all k cs (visible n k (tag σ m θ))

      kept : (l : Mixed (k + n)) → Val (locals (base l) + (k + n)) → Bool
      kept l θ = passes-all _ (says (base l)) θ && (holds-all (clauses l) θ && wanted (locals (base l)) θ)

      as-sum : (l : Mixed (k + n)) → size (rows* n k cs (σ , (s , l))) ≡ total (λ ρ → size (sift (kept l) (above (locals (base l)) (at ρ)))) (fill n σ)
      as-sum l = trans (cong size (sift-each _ _ (fill n σ))) (trans (size-each (fill n σ) _) (total-same _ _ (fill n σ) λ ρ _ →
        trans (cong size (sift-map _ (tag σ m) (completions* l (at ρ)))) (trans (size-map (tag σ m) _)
          (cong size (trans (sift-sift (wanted m) (holds-all (clauses l)) (completions (base l) (at ρ))) (sift-sift _ (passes-all _ (says (base l))) (above m (at ρ))))))))
        where m = locals (base l)

      Meets : (l : Mixed (k + n)) → Val (locals (base l) + (k + n)) → Set
      Meets l θ = In _ θ (opened (locals (base l)) (seen n k σ s)) × All _ θ (asked n k cs (base l))

      -- A row that is kept satisfies all that the store was told.
      told : (l : Mixed (k + n)) → let m = locals (base l) in (ρ : Bits n) → ρ ∈ fill n σ → (θ : Val (m + (k + n))) → θ ∈ above m (at ρ)
           → passes-all _ (says (base l)) θ ≡ true → wanted m θ ≡ true
           → Meets l θ
      told l ρ i θ a b w = opened-in m _ θ (subst (λ v → In (k + n) v (seen n k σ s)) (sym (above-rest m (at ρ) θ a)) (seen-in n k σ s ρ i))
        , fst (passes-all-⇔ _ (asked n k cs (base l)) θ) (trans (passes-++ _ (says (base l)) _ θ)
            (and-true _ _ b (trans (passes-lifted m (map (on-top n k) cs) θ) (trans (passes-all-top n k cs (rest m (k + n) θ)) w))))
        where m = locals (base l)

      -- On such a row both alternatives say the same.
      same-kept : (l : Mixed (k + n)) → let m = locals (base l) in (β : Store (m + (k + n))) → tell-all _ (opened m (seen n k σ s)) (asked n k cs (base l)) ≡ just β
                → (ρ : Bits n) → ρ ∈ fill n σ → (θ : Val (m + (k + n))) → θ ∈ above m (at ρ) → kept (on-free (given-part m (k + n) β) l) θ ≡ kept l θ
      same-kept l β e ρ i θ a = trans (cong (_&& (H′ && W)) (passes-++ _ F (says (base l)) θ)) (go R W refl refl)
        where
        m  = locals (base l)
        τ  = given-part m (k + n) β
        F  = fst (parted τ (clauses l))
        R  = passes-all _ (says (base l)) θ
        W  = wanted m θ
        H  = holds-all (clauses l) θ
        H′ = holds-all (snd (parted τ (clauses l))) θ
        off : (a b : Bool) → (a && (b && false)) ≡ false
        off true  true  = refl
        off true  false = refl
        off false b     = refl
        on : (a b : Bool) → ((a && true) && (b && true)) ≡ (a && b)
        on true  true  = refl
        on true  false = refl
        on false b     = refl
        lone : (a : Bool) → (a && true) ≡ a
        lone true  = refl
        lone false = refl
        dead-base : (a b : Bool) → ((a && false) && b) ≡ false
        dead-base true  b = refl
        dead-base false b = refl
        go : (b w : Bool) → R ≡ b → W ≡ w → ((passes-all _ F θ && b) && (H′ && w)) ≡ (b && (H && w))
        go false w     _ _ = dead-base (passes-all _ F θ) (H′ && w)
        go true  false _ _ = trans (off (passes-all _ F θ && true) H′) (sym (off true H))
        go true  true  u v = trans (on (passes-all _ F θ) H′) (trans (same-clauses m τ θ (fst (fst (split m (k + n) θ β) in-store)) (clauses l)) (sym (lone H)))
          where
          in-store : In _ θ β
          in-store = snd (subst (λ t → Exact _ t (Meets l)) e (tell-all-exact _ (opened m (seen n k σ s)) (asked n k cs (base l))) θ) (told l ρ i θ a u v)

      none-kept : (l : Mixed (k + n)) → let m = locals (base l) in tell-all _ (opened m (seen n k σ s)) (asked n k cs (base l)) ≡ nothing
                → (ρ : Bits n) → ρ ∈ fill n σ → (θ : Val (m + (k + n))) → θ ∈ above m (at ρ) → kept l θ ≡ false
      none-kept l e ρ i θ a = go _ _ (holds-all (clauses l) θ) refl refl
        where
        m = locals (base l)
        go : (b w h : Bool) → passes-all _ (says (base l)) θ ≡ b → wanted m θ ≡ w → (b && (h && w)) ≡ false
        go false w     h     _ _ = refl
        go true  false true  _ _ = refl
        go true  false false _ _ = refl
        go true  true  h     u v = ⊥-elim (subst (λ t → Exact _ t (Meets l)) e (tell-all-exact _ (opened m (seen n k σ s)) (asked n k cs (base l))) θ (told l ρ i θ a u v))

  -- The free classes keep the number of rows, and a contradiction has none.
  same-rows : (z : Found* n k) → count n k cs z ≡ size (rows* n k cs z)
  same-rows (σ , (s , l)) = by (solved n k cs (σ , (s , l))) refl
    where
    open One σ s
    m = locals (base l)
    by : (t : Maybe (Store (m + (k + n)))) → solved n k cs (σ , (s , l)) ≡ t → count n k cs (σ , (s , l)) ≡ size (rows* n k cs (σ , (s , l)))
    by t e = trans (cong counted {y = t} e) (go t e)
      where
      counted : Maybe (Store (m + (k + n))) → Nat
      counted t = total (λ b → completions-of n k cs (σ , (s , b))) (groups-of (on-store m l t))
      go : (t : Maybe (Store (m + (k + n)))) → solved n k cs (σ , (s , l)) ≡ t → counted t ≡ size (rows* n k cs (σ , (s , l)))
      go nothing  e = sym (trans (as-sum l) (trans (total-same _ (λ _ → 0) (fill n σ) λ ρ i → trans (cong size (sift-on _ (λ _ → false) (above m (at ρ)) (none-kept l e ρ i))) (cong size (sift-none (above m (at ρ))))) (zeros (fill n σ))))
        where
        zeros : (xs : List A) → total (λ _ → 0) xs ≡ 0
        zeros []       = refl
        zeros (_ ∷ xs) = zeros xs
      go (just β) e = trans (same-by-name n k cs (σ , (s , l′))) (trans (sym (one-count n k cs (σ , (s , l′)))) (trans (as-sum l′)
        (trans (total-same _ _ (fill n σ) λ ρ i → cong size (sift-on (kept l′) (kept l) (above m (at ρ)) (same-kept l β e ρ i))) (sym (as-sum l)))))
        where l′ = on-free (given-part m (k + n) β) l

  same-count : (z : Found* n k) → count n k cs z ≡ count* n k cs z
  same-count z = trans (same-rows z) (one-count n k cs z)

  as-by-name : (z : Found* n k) → count n k cs z ≡ count-by-name n k cs z
  as-by-name z = trans (same-count z) (sym (same-by-name n k cs z))

  -- The tags come in the same order, each with the same number.
  same-tags : (zs : List (Found* n k)) → by-tag n k cs zs ≡ by-tag-before n k cs zs
  same-tags []       = refl
  same-tags (z ∷ zs) = trans (cong (λ c → (fst z , c) ∷ by-tag n k cs zs) (same-count z)) (cong ((fst z , count* n k cs z) ∷_) (same-tags zs))

  same-now : (key : Keys n) (f : Nat) (t : Search* n k) → counted-now n k key f cs t ≡ counted-before n k key f cs t
  same-now key f t = total-same _ _ (answers (runtime* n k key f t)) λ z _ → same-count z

  -- The specification: all completions, filtered by every clause and by the caller
  exact : (key : Keys n) → Distinct n key → (f : Nat) (t : Search* n k) → size (filtered n k cs (expanded* n k f t)) ≡ counted-now n k key f cs t
  exact key d f t = trans (exact-before n k key d f cs t) (sym (same-now key f t))

------------------------------------------------------------------------
-- 3. The number of cases

private
  named-by : {m j : Nat} (cs : List (Clause m j)) (x : Var j) → x ∈ names cs → Σ (Clause m j) λ c → (c ∈ cs) × (common c ≡ x)
  named-by []       x ()
  named-by (c ∷ cs) x i = go (listed (common c) (names cs)) i
    where
    later : x ∈ names cs → Σ _ λ d → (d ∈ (c ∷ cs)) × (common d ≡ x)
    later i = let d , k , e = named-by cs x i in d , inr k , e
    go : (b : Bool) → x ∈ unless-listed b (common c) (names cs) → Σ _ λ d → (d ∈ (c ∷ cs)) × (common d ≡ x)
    go true  i       = later i
    go false (inl e) = c , inl refl , e
    go false (inr i) = later i

  listed-in : {j : Nat} (x : Var j) (xs : List (Var j)) → listed x xs ≡ true → x ∈ xs
  listed-in x []       ()
  listed-in x (y ∷ ys) e = go (same-name x y) refl e
    where
    go : (b : Bool) → same-name x y ≡ b → (b || listed x ys) ≡ true → x ∈ (y ∷ ys)
    go true  u e = inl (sym (same-name-right x y u))
    go false u e = inr (listed-in x ys e)

  has-name : {m j : Nat} (cs : List (Clause m j)) (c : Clause m j) → c ∈ cs → common c ∈ names cs
  has-name []       c ()
  has-name (d ∷ cs) c i = go (listed (common d) (names cs)) refl i
    where
    go : (b : Bool) → listed (common d) (names cs) ≡ b → c ∈ (d ∷ cs) → common c ∈ unless-listed b (common d) (names cs)
    go true  u (inl e) = subst (λ d → common d ∈ names cs) e (listed-in (common d) (names cs) u)
    go true  u (inr i) = has-name cs c i
    go false u (inl e) = inl (cong common e)
    go false u (inr i) = inr (has-name cs c i)

  -- A list without repetitions isn't longer than one that has all its members.
  without : {a : A} (ys : List A) → a ∈ ys → List A
  without (y ∷ ys) (inl _) = ys
  without (y ∷ ys) (inr m) = y ∷ without ys m

  without-size : {a : A} (ys : List A) (m : a ∈ ys) → size ys ≡ suc (size (without ys m))
  without-size (y ∷ ys) (inl _) = refl
  without-size (y ∷ ys) (inr m) = cong suc (without-size ys m)

  still : {a b : A} (ys : List A) (m : a ∈ ys) → b ∈ ys → (b ≡ a → ⊥) → b ∈ without ys m
  still (y ∷ ys) (inl e) (inl f) n = ⊥-elim (n (trans (sym f) e))
  still (y ∷ ys) (inl e) (inr k) n = k
  still (y ∷ ys) (inr m) (inl f) n = inl f
  still (y ∷ ys) (inr m) (inr k) n = inr (still ys m k n)

  no-longer : {j : Nat} (xs ys : List (Var j)) → Once xs → ((a : Var j) → a ∈ xs → a ∈ ys) → size xs ≤ size ys
  no-longer []       ys o       f = tt
  no-longer (x ∷ xs) ys (n , o) f = subst (suc (size xs) ≤_) (sym (without-size ys m))
    (no-longer xs (without ys m) o λ a k → still ys m (f a (inr k)) λ e → n (subst (_∈ xs) e k))
    where m = f x (inl refl)

  ≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
  ≤-trans zero    b       c       p q = tt
  ≤-trans (suc a) zero    c       () q
  ≤-trans (suc a) (suc b) zero    p ()
  ≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

  ≤-more : (a b c : Nat) → a ≤ b → a ≤ c + b
  ≤-more a b zero    p = p
  ≤-more a b (suc c) p = ≤-suc a (c + b) (≤-more a b c p)

  ≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
  ≤-plus zero    b       c d p q = ≤-more c d b q
  ≤-plus (suc a) zero    c d () q
  ≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

  positive : (k : Nat) → 1 ≤ twice^ k
  positive zero    = tt
  positive (suc k) = ≤-more 1 (twice^ k) (twice^ k) (positive k)

  twice-≤ : (a b : Nat) → a ≤ b → twice^ a ≤ twice^ b
  twice-≤ zero    b       p = positive b
  twice-≤ (suc a) zero    ()
  twice-≤ (suc a) (suc b) p = ≤-plus (twice^ a) (twice^ b) (twice^ a) (twice^ b) (twice-≤ a b p) (twice-≤ a b p)

module _ {m j : Nat} (τ : Store j) where

  -- The free name behind a name, if it isn't known
  behind : Var j → Maybe (Var j)
  behind x = snd (free-form j τ (false , just x))

  -- Each clause that is left comes from one whose common name has this free name behind it.
  comes-from : (cs : List (Clause m j)) (d : Clause m j) → d ∈ snd (parted τ cs) → Σ (Clause m j) λ c → (c ∈ cs) × (behind (common c) ≡ just (common d))
  comes-from []       d ()
  comes-from (c ∷ cs) d i = go (free-form j τ (false , just (common c))) refl i
    where
    later : d ∈ snd (parted τ cs) → Σ (Clause m j) λ c′ → (c′ ∈ (c ∷ cs)) × (behind (common c′) ≡ just (common d))
    later i = let c′ , k , e = comes-from cs d i in c′ , inr k , e
    go : (f : Form j) → free-form j τ (false , just (common c)) ≡ f → d ∈ snd (put-in f c (parted τ cs)) → Σ (Clause m j) λ c′ → (c′ ∈ (c ∷ cs)) × (behind (common c′) ≡ just (common d))
    go (p , nothing) e i       = later i
    go (p , just x)  e (inl u) = c , inl refl , trans (cong snd e) (cong (λ d → just (common d)) u)
    go (p , just x)  e (inr i) = later i

  -- The names that are left are open, so by `any-bits` each choice of their bits is possible.
  names-open : (cs : List (Clause m j)) (x : Var j) → x ∈ names (snd (parted τ cs)) → Open j τ x
  names-open cs x i = let d , k , e = named-by (snd (parted τ cs)) x i ; c , _ , u = comes-from cs d k in
    subst (Open j τ) e (at (free-form j τ (false , just (common c))) (free-form-settled j τ (false , just (common c))) u)
    where
    at : {x : Var j} (f : Form j) → Settled j τ f → snd f ≡ just x → Open j τ x
    at (p , nothing) s ()
    at (p , just y)  s u = subst (λ r → Settled j τ (p , r)) u s

  private
    to-list : Maybe (Var j) → List (Var j)
    to-list nothing  = []
    to-list (just x) = x ∷ []

    all-behind : List (Var j) → List (Var j)
    all-behind xs = each xs λ x → to-list (behind x)

    no-more-behind : (xs : List (Var j)) → size (all-behind xs) ≤ size xs
    no-more-behind []       = tt
    no-more-behind (x ∷ xs) = go (behind x)
      where
      go : (b : Maybe (Var j)) → size (to-list b ++ all-behind xs) ≤ suc (size xs)
      go nothing  = ≤-suc (size (all-behind xs)) (size xs) (no-more-behind xs)
      go (just _) = no-more-behind xs

    in-behind : (xs : List (Var j)) (y x : Var j) → y ∈ xs → behind y ≡ just x → x ∈ all-behind xs
    in-behind []       y x ()      e
    in-behind (z ∷ xs) y x (inl i) e = subst (λ b → x ∈ (to-list b ++ all-behind xs)) (sym (trans (cong behind i) e)) (inl refl)
    in-behind (z ∷ xs) y x (inr i) e = ∈-++ʳ (to-list (behind z)) (in-behind xs y x i e)

  fewer-names : (cs : List (Clause m j)) → size (names (snd (parted τ cs))) ≤ size (names cs)
  fewer-names cs = ≤-trans (size (names (snd (parted τ cs)))) (size (all-behind (names cs))) (size (names cs))
    (no-longer _ _ (names-once (snd (parted τ cs))) λ x i → let d , k , e = named-by (snd (parted τ cs)) x i ; c , l , u = comes-from cs d k in
      in-behind (names cs) (common c) x (has-name cs c l) (trans u (cong just e)))
    (no-more-behind (names cs))

-- Two cases for each free name that is left, and never more than by names
free-number : {j : Nat} (τ : Store j) (l : Mixed j) → size (groups (on-free τ l)) ≡ twice^ (size (names (snd (parted τ (clauses l)))))
free-number τ l = group-number (on-free τ l)

no-more-cases : (n k : Nat) (cs : Problem k) (z : Found* n k) → size (free-groups n k cs z) ≤ size (groups (mixed-of z))
no-more-cases n k cs z = by (solved n k cs z)
  where
  l = mixed-of z
  m = locals (base l)
  by : (t : Maybe (Store (m + (k + n)))) → size (groups-of (on-store m l t)) ≤ size (groups l)
  by nothing  = tt
  by (just β) = subst (_≤ size (groups l)) (sym (free-number τ l)) (subst (twice^ (size (names (snd (parted τ (clauses l))))) ≤_) (sym (group-number l)) (twice-≤ (size (names (snd (parted τ (clauses l))))) (size (names (clauses l))) (fewer-names τ (clauses l))))
    where τ = given-part m (k + n) β
