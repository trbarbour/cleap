{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24S, the theorems. A total row passes exactly one case if it satisfies the base and
-- every clause, and none otherwise. So the cases share no row and miss none, and for each
-- answer of the runtime their count is CA23I's. There are 2 to the number of different names
-- of them, never more than CA23I's 2 to the number of clauses.
module CA24S.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (answers ; _≤_ ; ≤-refl ; ≤-suc)
open import CA13H.Language using (Var ; Val ; Problem ; _is_ ; look)
open import CA13H.Brute using (same ; sift ; passes ; passes-all) renaming (put to choose)
open import CA15B.Program using (Bits ; Partial)
open import CA15B.Link using (Keys ; Distinct)
open import CA15B.Count using (fill ; twice^)
open import CA15C.Finite using (size)
open import CA15D.Rows using (map ; above)
open import CA18C.Spec using (seen-under)
open import CA18C.Exact using (valuation ; beside)
open import CA18H.Lists using (total ; total-same ; size-each)
open import CA19D.Spec using (Branch ; branch ; locals ; says ; skip ; completions ; Tagged ; visible ; filtered)
open import CA19D.Counts using (sift-each ; sift-map)
open import CA20E.Count using () renaming (completions to completions-of)
open import CA21I.Count using (Clause ; common ; if-common ; if-own ; own-is ; holds)
open import CA21I.Exact using (sift-sift ; total-add)
open import CA23I.Cases using (Mixed ; mixed ; base ; clauses ; Found* ; Search* ; as-case ; mixed-of ; runtime* ; holds-all) renaming (count to count* ; by-tag* to by-tag-before ; counted-now to counted-before ; cases to cases-before)
open import CA23I.Exact using (completions* ; expanded* ; rows* ; one-count ; no-clause ; case-number) renaming (exact to exact-before)
open import CA24S.Groups

private variable
  A B : Set

------------------------------------------------------------------------
-- Bits, sums and lists

one : Bool → Nat
one true  = 1
one false = 0

private
  +-zero : (a : Nat) → a + 0 ≡ a
  +-zero zero    = refl
  +-zero (suc a) = cong suc (+-zero a)

  +-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
  +-assoc zero    b c = refl
  +-assoc (suc a) b c = cong suc (+-assoc a b c)

  add : {a b c d : Nat} → a ≡ b → c ≡ d → a + c ≡ b + d
  add refl refl = refl

  both : {a b c d : Bool} → a ≡ b → c ≡ d → (a && c) ≡ (b && d)
  both refl refl = refl

  &&-assoc : (a b c : Bool) → ((a && b) && c) ≡ (a && (b && c))
  &&-assoc true  b c = refl
  &&-assoc false b c = refl

  &&-swap : (a b c : Bool) → ((a && b) && c) ≡ (b && (a && c))
  &&-swap true  b     c = refl
  &&-swap false true  c = refl
  &&-swap false false c = refl

  total-++ : (g : A → Nat) (xs ys : List A) → total g (xs ++ ys) ≡ total g xs + total g ys
  total-++ g []       ys = refl
  total-++ g (x ∷ xs) ys = trans (cong (g x +_) (total-++ g xs ys)) (sym (+-assoc (g x) _ _))

  total-map : (g : B → Nat) (h : A → B) (xs : List A) → total g (map h xs) ≡ total (λ x → g (h x)) xs
  total-map g h []       = refl
  total-map g h (x ∷ xs) = cong (g (h x) +_) (total-map g h xs)

  total-zero : (xs : List A) → total (λ _ → 0) xs ≡ 0
  total-zero []       = refl
  total-zero (x ∷ xs) = total-zero xs

  either-first : (g : A → B → Nat) (xs : List A) (bs : List B) → total (λ x → total (g x) bs) xs ≡ total (λ b → total (λ x → g x b) xs) bs
  either-first g xs []       = total-zero xs
  either-first g xs (b ∷ bs) = trans (total-add (λ x → g x b) (λ x → total (g x) bs) xs) (cong (total (λ x → g x b) xs +_) (either-first g xs bs))

  size-map : (g : A → B) (xs : List A) → size (map g xs) ≡ size xs
  size-map g []       = refl
  size-map g (_ ∷ xs) = cong suc (size-map g xs)

  size-++ : (xs ys : List A) → size (xs ++ ys) ≡ size xs + size ys
  size-++ []       ys = refl
  size-++ (_ ∷ xs) ys = cong suc (size-++ xs ys)

  -- How many pass is a sum of ones.
  passing : (P : A → Bool) (xs : List A) → size (sift P xs) ≡ total (λ x → one (P x)) xs
  passing P []       = refl
  passing P (x ∷ xs) = by (P x)
    where
    by : (b : Bool) → size (choose b x (sift P xs)) ≡ one b + total (λ x → one (P x)) xs
    by true  = cong suc (passing P xs)
    by false = passing P xs

  passes-++ : (n : Nat) (ds es : Problem n) (θ : Val n) → passes-all n (ds ++ es) θ ≡ (passes-all n ds θ && passes-all n es θ)
  passes-++ n []       es θ = refl
  passes-++ n (d ∷ ds) es θ = trans (cong (passes n d θ &&_) (passes-++ n ds es θ)) (sym (&&-assoc (passes n d θ) _ _))

------------------------------------------------------------------------
-- 1. Names

same-name-right : {j : Nat} (x y : Var j) → same-name x y ≡ true → x ≡ y
same-name-right {suc j} (inl _) (inl _) e = refl
same-name-right {suc j} (inl _) (inr y) ()
same-name-right {suc j} (inr x) (inl _) ()
same-name-right {suc j} (inr x) (inr y) e = cong inr (same-name-right x y e)

same-name-self : {j : Nat} (x : Var j) → same-name x x ≡ true
same-name-self {suc j} (inl _) = refl
same-name-self {suc j} (inr x) = same-name-self x

private
  listed-in : {j : Nat} (x : Var j) (xs : List (Var j)) → listed x xs ≡ true → x ∈ xs
  listed-in x []       ()
  listed-in x (y ∷ ys) e = go (same-name x y) refl e
    where
    go : (b : Bool) → same-name x y ≡ b → (b || listed x ys) ≡ true → x ∈ (y ∷ ys)
    go true  u e = inl (sym (same-name-right x y u))
    go false u e = inr (listed-in x ys e)

  in-listed : {j : Nat} (x : Var j) (xs : List (Var j)) → x ∈ xs → listed x xs ≡ true
  in-listed x []       ()
  in-listed x (y ∷ ys) (inl e) = cong (_|| listed x ys) (trans (cong (same-name x) e) (same-name-self x))
  in-listed x (y ∷ ys) (inr i) = trans (cong (same-name x y ||_) (in-listed x ys i)) (or-true (same-name x y))
    where
    or-true : (b : Bool) → (b || true) ≡ true
    or-true true  = refl
    or-true false = refl

  -- Every common name is there.
  named : {m j : Nat} (cs : List (Clause m j)) (c : Clause m j) → c ∈ cs → common c ∈ names cs
  named []       c ()
  named (d ∷ cs) c i = go (listed (common d) (names cs)) refl i
    where
    go : (b : Bool) → listed (common d) (names cs) ≡ b → c ∈ (d ∷ cs) → common c ∈ unless-listed b (common d) (names cs)
    go true  u (inl e) = subst (λ d → common d ∈ names cs) e (listed-in _ _ u)
    go true  u (inr i) = named cs c i
    go false u (inl e) = inl (cong common e)
    go false u (inr i) = inr (named cs c i)

-- No name is there twice.
Once : {j : Nat} → List (Var j) → Set
Once []       = ⊤
Once (x ∷ xs) = (x ∈ xs → ⊥) × Once xs

names-once : {m j : Nat} (cs : List (Clause m j)) → Once (names cs)
names-once []       = tt
names-once (c ∷ cs) = go (listed (common c) (names cs)) refl
  where
  go : (b : Bool) → listed (common c) (names cs) ≡ b → Once (unless-listed b (common c) (names cs))
  go true  u = names-once cs
  go false u = (λ i → off (trans (sym u) (in-listed _ _ i))) , names-once cs
    where
    off : false ≡ true → ⊥
    off ()

names-fewer : {m j : Nat} (cs : List (Clause m j)) → size (names cs) ≤ size cs
names-fewer []       = tt
names-fewer (c ∷ cs) = go (listed (common c) (names cs))
  where
  go : (b : Bool) → size (unless-listed b (common c) (names cs)) ≤ suc (size cs)
  go true  = ≤-suc (size (names cs)) (size cs) (names-fewer cs)
  go false = names-fewer cs

------------------------------------------------------------------------
-- 2. One total row

module _ (m : Nat) {j : Nat} (cs : List (Clause m j)) (θ : Val (m + j)) where

  private
    bit : Var j → Bool
    bit x = look (m + j) θ (skip m x)

    N : Nat
    N = m + j

    if-on : Bool → Bool → Bool
    if-on true  b = b
    if-on false b = true

    -- All clauses on one name, and on some names
    on-name : Var j → List (Clause m j) → Bool
    on-name x []       = true
    on-name x (c ∷ cs) = if-on (same-name x (common c)) (holds c θ) && on-name x cs

    on-names : List (Var j) → Bool
    on-names []       = true
    on-names (x ∷ xs) = on-name x cs && on-names xs

    asked-right : (x : Var j) (b : Bool) → bit x ≡ b → (cs : List (Clause m j)) → passes-all N (demands x b cs) θ ≡ on-name x cs
    asked-right x b u []       = refl
    asked-right x b u (c ∷ cs) = go (same-name x (common c)) refl
      where
      o = passes N (own-is c (if-own c)) θ
      R = passes-all N (demands x b cs) θ
      here : (a b : Bool) → passes-all N (if-asked true (same a b) (own-is c (if-own c)) (demands x b cs)) θ ≡ ((same b a || o) && passes-all N (demands x b cs) θ)
      here true  true  = refl
      here true  false = refl
      here false true  = refl
      here false false = refl
      go : (s : Bool) → same-name x (common c) ≡ s → passes-all N (if-asked s (same (if-common c) b) (own-is c (if-own c)) (demands x b cs)) θ ≡ (if-on s (holds c θ) && on-name x cs)
      go true  e = trans (here (if-common c) b) (both (cong (λ d → same d (if-common c) || o) (trans (sym u) (cong bit (same-name-right x (common c) e)))) (asked-right x b u cs))
      go false e = asked-right x b u cs

    accepted : List (Problem N) → Nat
    accepted = total λ ds → one (passes-all N ds θ)

    one-side : (x : Var j) (b : Bool) (ds : Problem N) → passes-all N (with-bit m cs x b ds) θ ≡ (same (bit x) b && (passes-all N (demands x b cs) θ && passes-all N ds θ))
    one-side x b ds = cong (same (bit x) b &&_) (passes-++ N (demands x b cs) ds θ)

    accepts : (xs : List (Var j)) (ds : Problem N) → accepted (problems m cs xs ds) ≡ one (passes-all N ds θ && on-names xs)
    accepts []       ds = trans (+-zero _) (cong one (sym (and-true (passes-all N ds θ))))
      where
      and-true : (b : Bool) → (b && true) ≡ b
      and-true true  = refl
      and-true false = refl
    accepts (x ∷ xs) ds = trans (total-++ _ (problems m cs xs (with-bit m cs x true ds)) _) (trans (add (accepts xs (with-bit m cs x true ds)) (accepts xs (with-bit m cs x false ds)))
      (trans (add (cong (λ b → one (b && H)) (one-side x true ds)) (cong (λ b → one (b && H)) (one-side x false ds))) (go (bit x) refl)))
      where
      H = on-names xs
      D = passes-all N ds θ
      Q : Bool → Bool
      Q b = passes-all N (demands x b cs) θ
      turn : (b : Bool) → bit x ≡ b → one ((Q b && D) && H) ≡ one (D && (on-name x cs && H))
      turn b u = trans (cong (λ q → one ((q && D) && H)) (asked-right x b u cs)) (cong one (&&-swap (on-name x cs) D H))
      go : (b : Bool) → bit x ≡ b → one ((same b true && (Q true && D)) && H) + one ((same b false && (Q false && D)) && H) ≡ one (D && (on-name x cs && H))
      go true  u = trans (+-zero _) (turn true u)
      go false u = turn false u

    -- The names of the clauses are enough.
    from-true : (a b : Bool) → (a ≡ true → b ≡ true) → (b ≡ true → a ≡ true) → a ≡ b
    from-true true  b     f g = sym (f refl)
    from-true false false f g = refl
    from-true false true  f g = g refl

    split-true : (a b : Bool) → (a && b) ≡ true → (a ≡ true) × (b ≡ true)
    split-true true  b e = refl , e
    split-true false b ()

    all-of : (ds : List (Clause m j)) → ((c : Clause m j) → c ∈ ds → holds c θ ≡ true) → holds-all ds θ ≡ true
    all-of []       h = refl
    all-of (c ∷ ds) h = both (h c (inl refl)) (all-of ds λ d i → h d (inr i))

    of-all : (ds : List (Clause m j)) → holds-all ds θ ≡ true → (c : Clause m j) → c ∈ ds → holds c θ ≡ true
    of-all []       e c ()
    of-all (d ∷ ds) e c (inl i) = subst (λ d → holds d θ ≡ true) i (fst (split-true (holds d θ) _ e))
    of-all (d ∷ ds) e c (inr i) = of-all ds (snd (split-true (holds d θ) _ e)) c i

    name-true : (x : Var j) (ds : List (Clause m j)) → ((c : Clause m j) → c ∈ ds → holds c θ ≡ true) → on-name x ds ≡ true
    name-true x []       h = refl
    name-true x (c ∷ ds) h = both (go (same-name x (common c))) (name-true x ds λ d i → h d (inr i))
      where
      go : (b : Bool) → if-on b (holds c θ) ≡ true
      go true  = h c (inl refl)
      go false = refl

    of-name : (x : Var j) (ds : List (Clause m j)) → on-name x ds ≡ true → (c : Clause m j) → c ∈ ds → same-name x (common c) ≡ true → holds c θ ≡ true
    of-name x []       e c () s
    of-name x (d ∷ ds) e c (inl i) s = trans (cong (λ b → if-on b (holds c θ)) (sym s)) (subst (λ d → if-on (same-name x (common d)) (holds d θ) ≡ true) i (fst (split-true _ _ e)))
    of-name x (d ∷ ds) e c (inr i) s = of-name x ds (snd (split-true (if-on (same-name x (common d)) (holds d θ)) _ e)) c i s

    names-true : (xs : List (Var j)) → holds-all cs θ ≡ true → on-names xs ≡ true
    names-true []       e = refl
    names-true (x ∷ xs) e = both (name-true x cs (of-all cs e)) (names-true xs e)

    of-names : (xs : List (Var j)) → on-names xs ≡ true → (x : Var j) → x ∈ xs → on-name x cs ≡ true
    of-names []       e x ()
    of-names (y ∷ xs) e x (inl i) = subst (λ y → on-name y cs ≡ true) i (fst (split-true (on-name y cs) _ e))
    of-names (y ∷ xs) e x (inr i) = of-names xs (snd (split-true (on-name y cs) _ e)) x i

    names-enough : on-names (names cs) ≡ holds-all cs θ
    names-enough = from-true _ _ (λ e → all-of cs λ c i → of-name (common c) cs (of-names (names cs) e (common c) (named cs c i)) c i (same-name-self (common c))) (names-true (names cs))

  -- Disjoint and complete: how many of the cases a row passes
  once-or-never : (ds : Problem (m + j)) → total (λ es → one (passes-all (m + j) es θ)) (problems m cs (names cs) ds) ≡ one (passes-all (m + j) ds θ && holds-all cs θ)
  once-or-never ds = trans (accepts (names cs) ds) (cong (λ b → one (passes-all (m + j) ds θ && b)) names-enough)

------------------------------------------------------------------------
-- 3. The number of cases

problem-number : (m : Nat) {j : Nat} (cs : List (Clause m j)) (xs : List (Var j)) (ds : Problem (m + j)) → size (problems m cs xs ds) ≡ twice^ (size xs)
problem-number m cs []       ds = refl
problem-number m cs (x ∷ xs) ds = trans (size-++ (problems m cs xs (with-bit m cs x true ds)) _) (add (problem-number m cs xs _) (problem-number m cs xs _))

group-number : {j : Nat} (l : Mixed j) → size (groups l) ≡ twice^ (size (names (clauses l)))
group-number l = trans (size-map _ (grouped l)) (problem-number _ (clauses l) (names (clauses l)) _)

private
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

no-more-cases : {j : Nat} (l : Mixed j) → size (groups l) ≤ size (cases-before (base l) (clauses l))
no-more-cases l = subst (_≤ size (cases-before (base l) (clauses l))) (sym (group-number l))
  (subst (twice^ (size (names (clauses l))) ≤_) (sym (case-number (base l) (clauses l))) (twice-≤ (size (names (clauses l))) (size (clauses l)) (names-fewer (clauses l))))

------------------------------------------------------------------------
-- 4. The count, for any further test `P` and any values of the common bits

module _ {j : Nat} (l : Mixed j) (P : Val (locals (base l) + j) → Bool) (v : Val j) where

  private
    m = locals (base l)
    B? = passes-all (m + j) (says (base l))
    C? = holds-all (clauses l)

    and-false : (b : Bool) → one (b && false) ≡ 0
    and-false true  = refl
    and-false false = refl

    and-true : (b : Bool) → (b && true) ≡ b
    and-true true  = refl
    and-true false = refl

    -- One row, with the further test
    at-row : (θ : Val (m + j)) (p : Bool) → one (B? θ && (C? θ && p)) ≡ total (λ ds → one (passes-all (m + j) ds θ && p)) (grouped l)
    at-row θ true  = trans (cong (λ h → one (B? θ && h)) (and-true (C? θ))) (trans (sym (once-or-never m (clauses l) θ (says (base l))))
      (total-same _ _ (grouped l) λ ds _ → cong one (sym (and-true (passes-all (m + j) ds θ)))))
    at-row θ false = trans (cong one (sym (&&-assoc (B? θ) (C? θ) false))) (trans (and-false (B? θ && C? θ))
      (sym (trans (total-same _ (λ _ → 0) (grouped l) λ ds _ → and-false (passes-all (m + j) ds θ)) (total-zero (grouped l)))))

  of-groups : size (sift P (completions* l v)) ≡ total (λ ds → size (sift P (completions (branch m ds) v))) (grouped l)
  of-groups = trans (cong size (trans (sift-sift P C? (completions (base l) v)) (sift-sift _ B? (above m v)))) (trans (passing _ (above m v))
    (trans (total-same _ _ (above m v) λ θ _ → at-row θ (P θ)) (trans (either-first (λ θ ds → one (passes-all (m + j) ds θ && P θ)) (above m v) (grouped l))
      (total-same _ _ (grouped l) λ ds _ → trans (sym (passing _ (above m v))) (cong size (sym (sift-sift P (passes-all (m + j) ds) (above m v))))))))

------------------------------------------------------------------------
-- 5. One answer of the runtime

module _ (n k : Nat) (cs : Problem k) where

  private
    tag : (σ : Partial n) (m : Nat) → Val (m + (k + n)) → Tagged n k
    tag σ m θ = σ , (m , θ)

    wanted : (σ : Partial n) (m : Nat) → Val (m + (k + n)) → Bool
    wanted σ m θ = passes-all k cs (visible n k (tag σ m θ))

    -- The rows of an answer, over the path's region
    spread : (σ : Partial n) (m : Nat) (g : Bits n → List (Val (m + (k + n))))
           → size (filtered n k cs (each (fill n σ) λ ρ → map (tag σ m) (g ρ))) ≡ total (λ ρ → size (sift (wanted σ m) (g ρ))) (fill n σ)
    spread σ m g = trans (cong size (sift-each _ _ (fill n σ))) (trans (size-each (fill n σ) _)
      (total-same _ _ (fill n σ) λ ρ _ → trans (cong size (sift-map _ _ (g ρ))) (size-map (tag σ m) _)))

    all-kept : (xs : List A) → sift (λ _ → true) xs ≡ xs
    all-kept []       = refl
    all-kept (x ∷ xs) = cong (x ∷_) (all-kept xs)

  same-count : (z : Found* n k) → count n k cs z ≡ count* n k cs z
  same-count (σ , (s , l)) = trans (total-map _ (branch m) (grouped l)) (trans (total-same _ _ (grouped l) λ ds _ → case ds)
    (trans (sym (either-first (λ ρ ds → size (sift (wanted σ m) (completions (branch m ds) (at ρ)))) (fill n σ) (grouped l)))
      (trans (total-same _ _ (fill n σ) λ ρ _ → sym (of-groups l (wanted σ m) (at ρ))) (trans (sym (spread σ m λ ρ → completions* l (at ρ))) (one-count n k cs (σ , (s , l)))))))
    where
    m = locals (base l)
    at : Bits n → Val (k + n)
    at ρ = beside n k (seen-under n k s ρ) (valuation n ρ)
    -- A case has no clause any more, so CA23I's theorem is CA20E's.
    case : (ds : Problem (m + (k + n))) → completions-of n k cs (σ , (s , branch m ds)) ≡ total (λ ρ → size (sift (wanted σ m) (completions (branch m ds) (at ρ)))) (fill n σ)
    case ds = trans (sym (no-clause n k cs σ s (branch m ds))) (trans (sym (one-count n k cs (σ , (s , mixed (branch m ds) []))))
      (trans (spread σ m λ ρ → completions* (mixed (branch m ds) []) (at ρ)) (total-same _ _ (fill n σ) λ ρ _ → cong (λ xs → size (sift (wanted σ m) xs)) (all-kept (completions (branch m ds) (at ρ))))))

  -- The tags come in the same order, each with the same number.
  same-tags : (zs : List (Found* n k)) → by-tag n k cs zs ≡ by-tag-before n k cs zs
  same-tags []       = refl
  same-tags (z ∷ zs) = trans (cong (λ c → (fst z , c) ∷ by-tag n k cs zs) (same-count z)) (cong ((fst z , count* n k cs z) ∷_) (same-tags zs))

  same-now : (key : Keys n) (f : Nat) (t : Search* n k) → counted-now n k key f cs t ≡ counted-before n k key f cs t
  same-now key f t = total-same _ _ (answers (runtime* n k key f t)) λ z _ → same-count z

  -- The specification: all completions, filtered by every clause and by the caller
  exact : (key : Keys n) → Distinct n key → (f : Nat) (t : Search* n k) → size (filtered n k cs (expanded* n k f t)) ≡ counted-now n k key f cs t
  exact key d f t = trans (exact-before n k key d f cs t) (sym (same-now key f t))
