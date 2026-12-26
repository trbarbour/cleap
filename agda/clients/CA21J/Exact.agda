{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA21J, the theorem. A tuple is in the readout exactly if some tagged completion of the
-- runtime's answers shows it, and it is there once. From its place one gets such a completion.
module CA21J.Exact where

open import Kics.Base
open import Kics.Bag using (each ; to ; from ; ∈-each ; unique ; Discrete ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (answers ; status ; Exhausted)
open import CA13H.Language using (Var ; Val ; look ; _is_ ; Problem ; _⇔_)
open import CA13H.Brute using (sift ; passes ; passes-all ; same) renaming (put to choose)
open import CA15B.Program using (Bits ; none ; at) renaming (Var to Bit)
open import CA15B.Regions using (Path ; answer ; failure ; waiting ; paths ; _≟ᵇ_)
open import CA15B.Link using (Keys ; Distinct ; agree-none ; states)
open import CA15B.Count using (fill)
open import CA15C.Finite using (Once ; size ; inr-same ; inl≢inr ; val-discrete)
open import CA15D.Rows using (map ; above)
open import CA15D.Exact using (rest)
open import CA18C.Spec using (seen-under)
open import CA18C.Regions using (place)
open import CA18C.Exact using (valuation ; beside ; bits ; bottom ; valuation-bits ; look-place)
open import CA18H.Lists using (each-once ; one-once)
open import CA19C.Noted using (Success ; success ; successes ; later-of)
open import CA19C.Linked using (runtime-noted)
open import CA19C.Resumed using (path-by-path)
open import CA19D.Spec using (Search ; Leaf ; branch ; locals ; skip ; lifted ; Tagged ; outer ; completions ; expand ; filtered ; visible)
open import CA20E.Distinct using (common)
open import CA19D.Counts using (look-skip ; sift-each ; sift-map ; sift-cong ; passes-lifted)
open import CA19D.Hide using (entry)
open import CA19D.Whole using (narrowed-rows ; entry-rows)
open import CA20E.Count using (Found ; runtime ; as-path) renaming (completions to completions-of)
open import CA20E.Readout using (rows-before ; one-answer ; readout-now)
open import CA21J.Tuples

private variable
  A B : Set

------------------------------------------------------------------------
-- Lists and tests

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  and-parts : {a b : Bool} → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
  and-parts {true}  e = refl , e
  and-parts {false} ()

  and-both : {a b : Bool} → a ≡ true → b ≡ true → (a && b) ≡ true
  and-both refl e = e

  in-sift : (P : A → Bool) (xs : List A) {y : A} → y ∈ sift P xs → (y ∈ xs) × (P y ≡ true)
  in-sift P (x ∷ xs) {y} = by (P x) refl
    where
    by : (b : Bool) → P x ≡ b → y ∈ choose b x (sift P xs) → (y ∈ (x ∷ xs)) × (P y ≡ true)
    by true  e (inl q) = inl q , subst (λ z → P z ≡ true) q e
    by true  e (inr m) = let i , p = in-sift P xs m in inr i , p
    by false e m       = let i , p = in-sift P xs m in inr i , p

  to-sift : (P : A → Bool) (xs : List A) {y : A} → y ∈ xs → P y ≡ true → y ∈ sift P xs
  to-sift P (x ∷ xs) {y} (inl refl) e = by (P x) e
    where
    by : (b : Bool) → b ≡ true → x ∈ choose b x (sift P xs)
    by true  _ = inl refl
    by false ()
  to-sift P (x ∷ xs) {y} (inr m) e = by (P x)
    where
    by : (b : Bool) → y ∈ choose b x (sift P xs)
    by true  = inr (to-sift P xs m e)
    by false = to-sift P xs m e

  sift-sift : (P Q : A → Bool) (xs : List A) → sift P (sift Q xs) ≡ sift (λ x → P x && Q x) xs
  sift-sift P Q []       = refl
  sift-sift P Q (x ∷ xs) = by (P x) (Q x) refl
    where
    by : (p q : Bool) → P x ≡ p → sift P (choose q x (sift Q xs)) ≡ choose (p && q) x (sift (λ x → P x && Q x) xs)
    by true  true  e = trans (cong (λ b → choose b x (sift P (sift Q xs))) e) (cong (x ∷_) (sift-sift P Q xs))
    by false true  e = trans (cong (λ b → choose b x (sift P (sift Q xs))) e) (sift-sift P Q xs)
    by true  false e = sift-sift P Q xs
    by false false e = sift-sift P Q xs

  each-same : (g h : A → List B) → ((x : A) → g x ≡ h x) → (xs : List A) → each xs g ≡ each xs h
  each-same g h e []       = refl
  each-same g h e (x ∷ xs) = two (e x) (each-same g h e xs)
    where
    two : {a a′ b b′ : List _} → a ≡ a′ → b ≡ b′ → a ++ b ≡ a′ ++ b′
    two refl refl = refl

  passes-++ : (w : Nat) (cs ds : Problem w) (θ : Val w) → passes-all w (cs ++ ds) θ ≡ (passes-all w cs θ && passes-all w ds θ)
  passes-++ w []       ds θ = refl
  passes-++ w (c ∷ cs) ds θ = trans (cong (passes w c θ &&_) (passes-++ w cs ds θ)) (sym (and-assoc (passes w c θ)))
    where
    and-assoc : (a : Bool) {b c : Bool} → ((a && b) && c) ≡ (a && (b && c))
    and-assoc true  = refl
    and-assoc false = refl

  in-map : (g : A → B) (xs : List A) {y : B} → y ∈ map g xs → Σ A λ x → (x ∈ xs) × (g x ≡ y)
  in-map g (x ∷ xs) (inl e) = x , inl refl , e
  in-map g (x ∷ xs) (inr m) = let z , i , e = in-map g xs m in z , inr i , e

  to-map : (g : A → B) (xs : List A) {x : A} → x ∈ xs → g x ∈ map g xs
  to-map g (x ∷ xs) (inl e) = inl (cong g e)
  to-map g (x ∷ xs) (inr m) = inr (to-map g xs m)

  map-once : Discrete B → (g : A → B) → ((x y : A) → g x ≡ g y → x ≡ y) → (xs : List A) → Once xs → Once (map g xs)
  map-once d g i (x ∷ xs) o y (inl e) (inl f) = cong inl (unique d e f)
  map-once d g i (x ∷ xs) o y (inl e) (inr m) = let z , j , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr j)))
  map-once d g i (x ∷ xs) o y (inr m) (inl e) = let z , j , f = in-map g xs m in ⊥-elim (inl≢inr (o z (inl (i x z (trans e (sym f)))) (inr j)))
  map-once d g i (x ∷ xs) o y (inr p) (inr q) = cong inr (map-once d g i xs (λ a p q → inr-same (o a (inr p) (inr q))) y p q)

  two-once : Once two-bits
  two-once a (inl p)        (inl q)        = cong inl (unique _≟ᵇ_ p q)
  two-once a (inl p)        (inr (inl q))  = ⊥-elim (true≢false (trans q (sym p)))
  two-once a (inl p)        (inr (inr ()))
  two-once a (inr (inl p))  (inl q)        = ⊥-elim (true≢false (trans p (sym q)))
  two-once a (inr (inl p))  (inr (inl q))  = cong (λ e → inr (inl e)) (unique _≟ᵇ_ p q)
  two-once a (inr (inl p))  (inr (inr ()))
  two-once a (inr (inr ())) _

------------------------------------------------------------------------
-- The common bits by their own names. A selected one shows CA20E's `common`.

common-bit : (n k : Nat) → Bit n → Var (k + n)
common-bit n k i = skip k (place n i)

shows-common : (n k : Nat) (i : Bit n) (x : Tagged n k) → look (k + n) (outer (snd x)) (common-bit n k i) ≡ at n i (common x)
shows-common n k i x = trans (look-skip k θ (place n i)) (trans (cong (λ ω → look n ω (place n i)) (trans (same-rest k θ) (sym (valuation-bits n (bottom n k θ))))) (look-place n i (bits n (bottom n k θ))))
  where
  θ = outer (snd x)
  same-rest : (k : Nat) (θ : Val (k + n)) → rest k n θ ≡ bottom n k θ
  same-rest zero    θ       = refl
  same-rest (suc k) (θ , _) = same-rest k θ

------------------------------------------------------------------------
-- An answer that is asked for more has the completions that satisfy it.

module _ (n k : Nat) (cs : Problem k) where

  private
    w = k + n

  meets : Problem w → Tagged n k → Bool
  meets ds x = passes-all w ds (outer (snd x))

  private
    caller? : Tagged n k → Bool
    caller? x = passes-all k cs (visible n k x)

    expand-asked : (ds : Problem w) (z : Found n k) → expand n k (as-path (asked ds z)) ≡ sift (meets ds) (expand n k (as-path z))
    expand-asked ds (σ , (s , branch m as)) = trans (each-same _ _ (λ ρ → one-row (beside n k (seen-under n k s ρ) (valuation n ρ))) (fill n σ)) (sym (sift-each (meets ds) _ (fill n σ)))
      where
      tag : Val (m + w) → Tagged n k
      tag θ = σ , (m , θ)
      as? = passes-all (m + w) as
      ds? : Val (m + w) → Bool
      ds? θ = passes-all w ds (rest m w θ)
      one-row : (v : Val w) → map tag (sift (passes-all (m + w) (lifted m ds ++ as)) (above m v)) ≡ sift (meets ds) (map tag (sift as? (above m v)))
      one-row v = trans (cong (map tag) (trans (sift-cong _ (λ θ → ds? θ && as? θ) (λ θ → trans (passes-++ (m + w) (lifted m ds) as θ) (cong (_&& as? θ) (passes-lifted m ds θ))) (above m v)) (sym (sift-sift ds? as? (above m v)))))
        (sym (sift-map (meets ds) tag (sift as? (above m v))))

    as-filtered : (z : Found n k) → rows-before n k cs z ≡ filtered n k cs (expand n k (as-path z))
    as-filtered z = trans (narrowed-rows n k cs (entry n k (as-path z))) (cong (filtered n k cs) (entry-rows n k (as-path z)))

  -- Both ways, for one completion
  asked-out : (ds : Problem w) (z : Found n k) (x : Tagged n k) → x ∈ rows-before n k cs (asked ds z) → (x ∈ rows-before n k cs z) × (meets ds x ≡ true)
  asked-out ds z x m = let i , p = in-sift caller? _ (subst (x ∈_) (trans (as-filtered (asked ds z)) (cong (filtered n k cs) (expand-asked ds z))) m) ; j , q = in-sift (meets ds) _ i in
    subst (x ∈_) (sym (as-filtered z)) (to-sift caller? (expand n k (as-path z)) j p) , q

  asked-in : (ds : Problem w) (z : Found n k) (x : Tagged n k) → x ∈ rows-before n k cs z → meets ds x ≡ true → x ∈ rows-before n k cs (asked ds z)
  asked-in ds z x m q = let j , p = in-sift caller? _ (subst (x ∈_) (as-filtered z) m) in
    subst (x ∈_) (sym (trans (as-filtered (asked ds z)) (cong (filtered n k cs) (expand-asked ds z)))) (to-sift caller? (sift (meets ds) (expand n k (as-path z))) (to-sift (meets ds) (expand n k (as-path z)) j q) p)

------------------------------------------------------------------------
-- The question "is anything left" is answered rightly, with a completion.

  Completion : List (Found n k) → Set
  Completion zs = Σ (Tagged n k) λ x → x ∈ each zs (rows-before n k cs)

  private
    first-member : (xs : List A) → positive (size xs) ≡ true → Σ A λ x → x ∈ xs
    first-member []       ()
    first-member (x ∷ xs) _ = x , inl refl

    some-member : (xs : List A) {x : A} → x ∈ xs → positive (size xs) ≡ true
    some-member (x ∷ xs) _ = refl

  left-found : (ds : Problem w) (zs : List (Found n k)) → any-left n k cs ds zs ≡ true → Σ (Tagged n k) λ x → (x ∈ each zs (rows-before n k cs)) × (meets ds x ≡ true)
  left-found ds []       ()
  left-found ds (z ∷ zs) e = by (positive (completions-of n k cs (asked ds z))) refl e
    where
    by : (b : Bool) → positive (completions-of n k cs (asked ds z)) ≡ b → (b || any-left n k cs ds zs) ≡ true
       → Σ (Tagged n k) λ x → (x ∈ each (z ∷ zs) (rows-before n k cs)) × (meets ds x ≡ true)
    by true  p _ = let x , m = first-member (rows-before n k cs (asked ds z)) (trans (cong positive (one-answer n k cs (asked ds z))) p) ; i , q = asked-out ds z x m in x , ∈-++ˡ (rows-before n k cs z) i , q
    by false p e = let x , m , q = left-found ds zs e in x , ∈-++ʳ (rows-before n k cs z) m , q

  left-there : (ds : Problem w) (zs : List (Found n k)) (x : Tagged n k) → x ∈ each zs (rows-before n k cs) → meets ds x ≡ true → any-left n k cs ds zs ≡ true
  left-there ds (z ∷ zs) x m q = by (∈-++⁻ (rows-before n k cs z) m)
    where
    or-first : {a b : Bool} → a ≡ true → (a || b) ≡ true
    or-first refl = refl
    or-second : (a : Bool) {b : Bool} → b ≡ true → (a || b) ≡ true
    or-second true  e = refl
    or-second false e = e
    by : (x ∈ rows-before n k cs z) ⊎ (x ∈ each zs (rows-before n k cs)) → any-left n k cs ds (z ∷ zs) ≡ true
    by (inl i) = or-first (trans (cong positive (sym (one-answer n k cs (asked ds z)))) (some-member _ (asked-in ds z x i q)))
    by (inr i) = or-second (positive (completions-of n k cs (asked ds z))) (left-there ds zs x i q)

------------------------------------------------------------------------
-- The tuples

  Shown-by : (j : Nat) → Selection w j → Problem w → List (Found n k) → Val j → Set
  Shown-by j s ds zs v = Σ (Tagged n k) λ x → (x ∈ each zs (rows-before n k cs)) × ((meets ds x ≡ true) × (tuple-of n k j s x ≡ v))

  private
    same-true : (a b : Bool) → same a b ≡ true → a ≡ b
    same-true true  true  _ = refl
    same-true false false _ = refl
    same-true true  false ()
    same-true false true  ()
    same-self : (a : Bool) → same a a ≡ true
    same-self true  = refl
    same-self false = refl

    if-true : (b : Bool) (xs : List A) {y : A} → y ∈ only-if b xs → (b ≡ true) × (y ∈ xs)
    if-true true  xs m = refl , m
    if-true false xs ()
    then-in : (b : Bool) (xs : List A) {y : A} → b ≡ true → y ∈ xs → y ∈ only-if b xs
    then-in true  xs _ m = m
    then-in false xs () _

    bit-in : (b : Bool) → b ∈ two-bits
    bit-in false = inl refl
    bit-in true  = inr (inl refl)

    pair≡ : {j : Nat} {v v′ : Val j} {b b′ : Bool} → v ≡ v′ → b ≡ b′ → _≡_ {A = Val (suc j)} (v , b) (v′ , b′)
    pair≡ refl refl = refl

    -- The tuples with one value of the last selected bit
    part : (j : Nat) → Selection w (suc j) → Problem w → List (Found n k) → Bool → List (Val (suc j))
    part j (s , y) ds zs b = map (_, b) (tuples n k j s cs (y is b ∷ ds) zs)

  -- A tuple brings a completion that shows it.
  witness : (j : Nat) (s : Selection w j) (ds : Problem w) (zs : List (Found n k)) (v : Val j) → v ∈ tuples n k j s cs ds zs → Shown-by j s ds zs v
  witness zero    s       ds zs v m = let x , i , q = left-found ds zs (fst (if-true _ _ m)) in x , i , q , refl
  witness (suc j) (s , y) ds zs v m =
    let b , _ , i = to (∈-each two-bits (part j (s , y) ds zs)) (snd (if-true (any-left n k cs ds zs) (each two-bits (part j (s , y) ds zs)) m)) ; u , l , e = in-map (_, b) (tuples n k j s cs (y is b ∷ ds) zs) i
        x , h , q , p = witness j s (y is b ∷ ds) zs u l ; q₁ , q₂ = and-parts q
    in x , h , q₂ , trans (pair≡ p (same-true _ b q₁)) e

  -- And each completion shows a tuple of the list.
  listed : (j : Nat) (s : Selection w j) (ds : Problem w) (zs : List (Found n k)) (x : Tagged n k) → x ∈ each zs (rows-before n k cs) → meets ds x ≡ true → tuple-of n k j s x ∈ tuples n k j s cs ds zs
  listed zero    s       ds zs x h q = then-in _ _ (left-there ds zs x h q) (inl refl)
  listed (suc j) (s , y) ds zs x h q = then-in (any-left n k cs ds zs) (each two-bits (part j (s , y) ds zs)) (left-there ds zs x h q) (from (∈-each two-bits (part j (s , y) ds zs))
    (b , bit-in b , to-map (_, b) (tuples n k j s cs (y is b ∷ ds) zs) (listed j s (y is b ∷ ds) zs x h (and-both (same-self b) q))))
    where b = look w (outer (snd x)) y

  -- Once each
  no-repeat : (j : Nat) (s : Selection w j) (ds : Problem w) (zs : List (Found n k)) → Once (tuples n k j s cs ds zs)
  no-repeat zero    s       ds zs = by (any-left n k cs ds zs)
    where
    by : (b : Bool) → Once (only-if b (tt ∷ []))
    by true  = one-once (val-discrete 0) tt
    by false _ ()
  no-repeat (suc j) (s , y) ds zs = by (any-left n k cs ds zs)
    where
    here = part j (s , y) ds zs
    from-part : (b : Bool) (v : Val (suc j)) → v ∈ here b → snd v ≡ b
    from-part b v m = let _ , _ , e = in-map (_, b) (tuples n k j s cs (y is b ∷ ds) zs) m in sym (cong snd e)
    by : (b : Bool) → Once (only-if b (each two-bits here))
    by true  = each-once two-bits here snd from-part two-once λ b → map-once (val-discrete (suc j)) (_, b) (λ u v e → cong fst e) _ (no-repeat j s (y is b ∷ ds) zs)
    by false _ ()

------------------------------------------------------------------------
-- The runtime

module _ (n k j : Nat) (key : Keys n) (d : Distinct n key) (s : Selection (k + n) j) (cs : Problem k) (t : Search n k) where

  now : Nat → List (Val j)
  now f = answers (tuples-now n k j key f s cs t)

  -- There is a completion at this fuel that shows the tuple.
  Seen : Nat → Val j → Set
  Seen f v = Σ (Tagged n k) λ x → (x ∈ readout-now n k key d f cs t) × (tuple-of n k j s x ≡ v)

  -- The main theorem. The first part carries the witness.
  exact : (f : Nat) (v : Val j) → v ∈ now f ⇔ Seen f v
  exact f v = (λ m → let x , h , _ , e = witness n k cs j s [] (answers (runtime n k key f t)) v m in x , h , e)
            , λ { (x , h , refl) → listed n k cs j s [] (answers (runtime n k key f t)) x h refl }

  distinct : (f : Nat) → Once (now f)
  distinct f = no-repeat n k cs j s [] (answers (runtime n k key f t))

  -- The status is the runtime's.
  same-status : (f : Nat) → status (tuples-now n k j key f s cs t) ≡ status (runtime n k key f t)
  same-status f = refl

  private
    noted-at : (f : Nat) → runtime n k key f t ≡ _
    noted-at f = runtime-noted n key d f [] (none n) (agree-none n key) t

    later : (f g : Nat) → answers (runtime n k key (f + g) t) ≡ each (paths n f (none n) t) (λ e → success e ++ later-of n g e)
    later f g = trans (cong answers (noted-at (f + g))) (path-by-path n f g (none n) t)

    stays-in : (g : Nat) (ps : List (Path n (Leaf n k))) {z : Found n k} → z ∈ successes ps → z ∈ each ps (λ e → success e ++ later-of n g e)
    stays-in g (e ∷ ps) {z} m = by (∈-++⁻ (success e) m)
      where
      by : (z ∈ success e) ⊎ (z ∈ successes ps) → z ∈ ((success e ++ later-of n g e) ++ each ps (λ e → success e ++ later-of n g e))
      by (inl i) = ∈-++ˡ (success e ++ later-of n g e) (∈-++ˡ (success e) i)
      by (inr i) = ∈-++ʳ (success e ++ later-of n g e) (stays-in g ps i)

    ended-stays : (g : Nat) (ps : List (Path n (Leaf n k))) → Exhausted (states ps) → each ps (λ e → success e ++ later-of n g e) ≡ successes ps
    ended-stays g []                     x = refl
    ended-stays g ((σ , answer a) ∷ ps)  x = cong ((σ , a) ∷_) (ended-stays g ps x)
    ended-stays g ((σ , failure) ∷ ps)   x = ended-stays g ps x
    ended-stays g ((σ , waiting _) ∷ ps) ()

  -- What a cut allows: a tuple that is there stays.
  stays : (f g : Nat) (v : Val j) → v ∈ now f → v ∈ now (f + g)
  stays f g v m = let x , h , e = fst (exact f v) m ; z , i , r = to (∈-each (answers (runtime n k key f t)) (rows-before n k cs)) h in
    snd (exact (f + g) v) (x , from (∈-each (answers (runtime n k key (f + g) t)) (rows-before n k cs))
      (z , subst (z ∈_) (sym (later f g)) (stays-in g (paths n f (none n) t) (subst (z ∈_) (cong answers (noted-at f)) i)) , r) , e)

  -- And what only an exhausted run allows: a tuple that isn't there never comes.
  final : (f : Nat) → Exhausted (status (runtime n k key f t)) → (g : Nat) → now (f + g) ≡ now f
  final f x g = cong (tuples n k j s cs []) (trans (later f g) (trans (ended-stays g (paths n f (none n) t) (subst (λ o → Exhausted (status o)) (noted-at f) x)) (sym (cong answers (noted-at f)))))
