{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA33K, what the map of families means. For each family and each path, the group has the
-- path exactly if a session of that family stands there (`Fits`). So a walk along the group
-- does what a pass over all sessions does, for a change that leaves other families alone
-- (`along-each`, `total-along-is`), and it meets as many names as the family has members
-- (`group-counts`). A family without members has no group (`Tidy`).
module CA33K.Groups where

open import Kics.Base
open import Agda.Builtin.Nat using (_==_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (_≤_)
open import CA14C.Project using () renaming (size to length)
open import CA30K.Charge using (==-self ; ==-reads)
open import CA31L.Common using (Member)
open import CA32K.Laws
open import CA32K.Named using (one-if ; total) renaming (each to each-entry)
open import CA33K.Families

private variable
  A E : Set

two : {X Y Z : Set} (f : X → Y → Z) {a a′ : X} {b b′ : Y} → a ≡ a′ → b ≡ b′ → f a b ≡ f a′ b′
two f refl refl = refl

------------------------------------------------------------------------
-- 1. Which paths a family has

only : Bool → Maybe ⊤
only true  = just tt
only false = nothing

in-family : Nat → Member A → Bool
in-family f M = f == Member.family M

which : Nat → Maybe (Member A) → Maybe ⊤
which f nothing  = nothing
which f (just M) = only (in-family f M)

Fits : Index Group → Index (Member A) → Set
Fits F T = (f : Nat) (p : Path) → find (members-of f F) p ≡ which f (find T p)

none-fit : Fits {A} leaf leaf
none-fit f p with path f
... | []      = refl
... | _ ∷ _   = refl

same-path? : (p q : Path) → (p ≡ q) ⊎ (p ≡ q → ⊥)
same-path? []          []          = inl refl
same-path? []          (_ ∷ _)     = inr (λ ())
same-path? (_ ∷ _)     []          = inr (λ ())
same-path? (false ∷ p) (true ∷ q)  = inr (λ ())
same-path? (true ∷ p)  (false ∷ q) = inr (λ ())
same-path? (false ∷ p) (false ∷ q) = by (same-path? p q)
  where
  by : (p ≡ q) ⊎ (p ≡ q → ⊥) → (_≡_ {A = Path} (false ∷ p) (false ∷ q)) ⊎ (_≡_ {A = Path} (false ∷ p) (false ∷ q) → ⊥)
  by (inl e) = inl (cong (false ∷_) e)
  by (inr d) = inr (λ e → d (cong rest e))
    where
    rest : Path → Path
    rest []      = []
    rest (_ ∷ r) = r
same-path? (true ∷ p)  (true ∷ q)  = by (same-path? p q)
  where
  by : (p ≡ q) ⊎ (p ≡ q → ⊥) → (_≡_ {A = Path} (true ∷ p) (true ∷ q)) ⊎ (_≡_ {A = Path} (true ∷ p) (true ∷ q) → ⊥)
  by (inl e) = inl (cong (true ∷_) e)
  by (inr d) = inr (λ e → d (cong rest e))
    where
    rest : Path → Path
    rest []      = []
    rest (_ ∷ r) = r

-- Two names are the same, or have different paths.
same-name? : (m n : Nat) → (m ≡ n) ⊎ (path m ≡ path n → ⊥)
same-name? m n = by (same-path? (path m) (path n))
  where
  by : (path m ≡ path n) ⊎ (path m ≡ path n → ⊥) → (m ≡ n) ⊎ (path m ≡ path n → ⊥)
  by (inl e) = inl (same-name m n e)
  by (inr d) = inr d

private
  apart-names : (m n : Nat) → (path m ≡ path n → ⊥) → (n == m) ≡ false
  apart-names m n d = by (n == m) refl
    where
    by : (b : Bool) → (n == m) ≡ b → b ≡ false
    by true  e = ⊥-elim (d (cong path (sym (==-reads n m e))))
    by false e = refl

------------------------------------------------------------------------
-- 2. A walk along a group

find-leaf : (p : Path) → find (leaf {E}) p ≡ nothing
find-leaf p = refl

-- The cases of the walk say one thing.
along-node : (g : E → E) (a : Group) (y : Maybe ⊤) (b : Group) (l : Index E) (x : Maybe E) (r : Index E) → along g (node a y b) (node l x r) ≡ node (along g a l) (if-there y g x) (along g b r)
along-node g leaf         nothing   leaf         l x r = refl
along-node g leaf         nothing   (node _ _ _) l x r = refl
along-node g (node _ _ _) nothing   leaf         l x r = refl
along-node g (node _ _ _) nothing   (node _ _ _) l x r = refl
along-node g leaf         (just tt) leaf         l x r = refl
along-node g leaf         (just tt) (node _ _ _) l x r = refl
along-node g (node _ _ _) (just tt) leaf         l x r = refl
along-node g (node _ _ _) (just tt) (node _ _ _) l x r = refl

module _ (g : E → E) where

  private
    kept : (x : Maybe E) → ((e : E) → x ≡ just e → g e ≡ e) → map-maybe g x ≡ x
    kept nothing  h = refl
    kept (just e) h = cong just (h e refl)

    unmoved : (T : Index E) → ((p : Path) (e : E) → find T p ≡ just e → g e ≡ e) → each-entry g T ≡ T
    unmoved leaf         h = refl
    unmoved (node l x r) h = trans (cong (λ l → node l (map-maybe g x) (each-entry g r)) (unmoved l (λ p → h (false ∷ p))))
      (two (node l) (kept x (h [])) (unmoved r (λ p → h (true ∷ p))))

  along-each : (G : Group) (T : Index E) → ((p : Path) (e : E) → find T p ≡ just e → find G p ≡ nothing → g e ≡ e) → along g G T ≡ each-entry g T
  along-each leaf         T            h = sym (unmoved T (λ p e f → h p e f refl))
  along-each (node a y b) leaf         h = refl
  along-each (node a y b) (node l x r) h = trans (along-node g a y b l x r) (trans (cong (λ l → node l (if-there y g x) (along g b r)) (along-each a l (λ p → h (false ∷ p))))
    (two (node (each-entry g l)) (here y (h [])) (along-each b r (λ p → h (true ∷ p)))))
    where
    here : (y : Maybe ⊤) → ((e : E) → x ≡ just e → y ≡ nothing → g e ≡ e) → if-there y g x ≡ map-maybe g x
    here nothing   h = sym (kept x (λ e f → h e f refl))
    here (just tt) h = refl

module _ (w : E → Nat) where

  private
    zero-there : (x : Maybe E) → ((e : E) → x ≡ just e → w e ≡ 0) → 0 ≡ of-maybe w x
    zero-there nothing  h = refl
    zero-there (just e) h = sym (h e refl)

    nothing-counts : (T : Index E) → ((p : Path) (e : E) → find T p ≡ just e → w e ≡ 0) → 0 ≡ total w T
    nothing-counts leaf         h = refl
    nothing-counts (node l x r) h = two _+_ (zero-there x (h [])) (two _+_ (nothing-counts l (λ p → h (false ∷ p))) (nothing-counts r (λ p → h (true ∷ p))))

  total-along-is : (G : Group) (T : Index E) → ((p : Path) (e : E) → find T p ≡ just e → find G p ≡ nothing → w e ≡ 0) → total-along w G T ≡ total w T
  total-along-is leaf         T            h = nothing-counts T (λ p e f → h p e f refl)
  total-along-is (node a y b) leaf         h = refl
  total-along-is (node a y b) (node l x r) h = two _+_ (here y (h [])) (two _+_ (total-along-is a l (λ p → h (false ∷ p))) (total-along-is b r (λ p → h (true ∷ p))))
    where
    here : (y : Maybe ⊤) → ((e : E) → x ≡ just e → y ≡ nothing → w e ≡ 0) → if-counted y (of-maybe w x) ≡ of-maybe w x
    here nothing   h = zero-there x (λ e f → h e f refl)
    here (just tt) h = refl

-- Who isn't in the group of a family that fits is in another family.
outside : (f : Nat) (F : Index Group) (T : Index (Member A)) → Fits F T → (p : Path) (M : Member A) → find T p ≡ just M → find (members-of f F) p ≡ nothing → in-family f M ≡ false
outside f F T Z p M e h = by (in-family f M) (trans (sym (trans (Z f p) (cong (which f) e))) h)
  where
  by : (b : Bool) → only b ≡ nothing → b ≡ false
  by true  ()
  by false h = refl

-- A group has as many names as there are sessions of its family.
group-counts : (f : Nat) (G : Group) (T : Index (Member A)) → ((p : Path) → find G p ≡ which f (find T p)) → entries G ≡ total (λ M → one-if (in-family f M)) T
group-counts {A} f = go
  where
  w : Member A → Nat
  w M = one-if (in-family f M)
  here : (y : Maybe ⊤) (x : Maybe (Member A)) → y ≡ which f x → of-maybe (λ _ → 1) y ≡ of-maybe w x
  here .nothing nothing  refl = refl
  here y        (just M) h    = trans (cong (of-maybe (λ _ → 1)) h) (by (in-family f M))
    where
    by : (b : Bool) → of-maybe (λ _ → 1) (only b) ≡ one-if b
    by true  = refl
    by false = refl
  go : (G : Group) (T : Index (Member A)) → ((p : Path) → find G p ≡ which f (find T p)) → entries G ≡ total w T
  go leaf         leaf         h = refl
  go leaf         (node l x r) h = two _+_ (here nothing x (h [])) (two _+_ (go leaf l (λ p → h (false ∷ p))) (go leaf r (λ p → h (true ∷ p))))
  go (node a y b) leaf         h = two _+_ (here y nothing (h [])) (two _+_ (go a leaf (λ p → h (false ∷ p))) (go b leaf (λ p → h (true ∷ p))))
  go (node a y b) (node l x r) h = two _+_ (here y x (h [])) (two _+_ (go a l (λ p → h (false ∷ p))) (go b r (λ p → h (true ∷ p))))

------------------------------------------------------------------------
-- 3. Joining and leaving a family

members-put : (f : Nat) (G : Group) (F : Index Group) → members-of f (put (path f) G F) ≡ G
members-put f G F = cong or-leaf (find-put (path f) G F)

members-put-other : (f k : Nat) (G : Group) (F : Index Group) → (path f ≡ path k → ⊥) → members-of k (put (path f) G F) ≡ members-of k F
members-put-other f k G F d = cong or-leaf (find-put-other (path f) (path k) G F d)

members-keep : (f : Nat) (G : Group) (F : Index Group) → members-of f (keep-group (path f) G F) ≡ G
members-keep f leaf           F = cong or-leaf (find-drop (path f) F)
members-keep f G@(node _ _ _) F = members-put f G F

members-keep-other : (f k : Nat) (G : Group) (F : Index Group) → (path f ≡ path k → ⊥) → members-of k (keep-group (path f) G F) ≡ members-of k F
members-keep-other f k leaf           F d = cong or-leaf (find-drop-other (path f) (path k) F d)
members-keep-other f k G@(node _ _ _) F d = members-put-other f k G F d

module _ (F : Index Group) (T : Index (Member A)) (Z : Fits F T) where

  join-fits : (n : Nat) (M : Member A) → find T (path n) ≡ nothing → Fits (join (Member.family M) n F) (put (path n) M T)
  join-fits n M e k p = by (same-name? (Member.family M) k) (same-path? (path n) p)
    where
    f = Member.family M
    by : (f ≡ k) ⊎ (path f ≡ path k → ⊥) → (path n ≡ p) ⊎ (path n ≡ p → ⊥) → find (members-of k (join f n F)) p ≡ which k (find (put (path n) M T) p)
    by (inl refl) (inl refl) = trans (cong (λ G → find G p) (members-put f _ F)) (trans (find-put (path n) tt (members-of f F)) (trans (sym (cong only (==-self f))) (cong (which f) (sym (find-put (path n) M T)))))
    by (inl refl) (inr d)    = trans (cong (λ G → find G p) (members-put f _ F)) (trans (find-put-other (path n) p tt (members-of f F) d) (trans (Z f p) (cong (which f) (sym (find-put-other (path n) p M T d)))))
    by (inr c)    (inl refl) = trans (cong (λ G → find G p) (members-put-other f k _ F c)) (trans (Z k p) (trans (cong (which k) e) (trans (sym (cong only (apart-names f k c))) (cong (which k) (sym (find-put (path n) M T))))))
    by (inr c)    (inr d)    = trans (cong (λ G → find G p) (members-put-other f k _ F c)) (trans (Z k p) (cong (which k) (sym (find-put-other (path n) p M T d))))

  -- A session that is there is found in its group, so it is taken out.
  leaves : (n : Path) (M : Member A) → find T n ≡ just M → leave (Member.family M) n F ≡ keep-group (path (Member.family M)) (drop n (members-of (Member.family M) F)) F
  leaves n M e with find (members-of (Member.family M) F) n | trans (Z (Member.family M) n) (trans (cong (which (Member.family M)) e) (cong only (==-self (Member.family M))))
  ... | just tt | _ = refl
  ... | nothing | ()

  leave-fits : (n : Path) (M : Member A) → find T n ≡ just M → Fits (leave (Member.family M) n F) (drop n T)
  leave-fits n M e k p = trans (cong (λ H → find (members-of k H) p) (leaves n M e)) (by (same-name? (Member.family M) k) (same-path? n p))
    where
    f = Member.family M
    H = keep-group (path f) (drop n (members-of f F)) F
    by : (f ≡ k) ⊎ (path f ≡ path k → ⊥) → (n ≡ p) ⊎ (n ≡ p → ⊥) → find (members-of k H) p ≡ which k (find (drop n T) p)
    by (inl refl) (inl refl) = trans (cong (λ G → find G p) (members-keep f (drop n (members-of f F)) F)) (trans (find-drop n (members-of f F)) (cong (which f) (sym (find-drop n T))))
    by (inl refl) (inr d)    = trans (cong (λ G → find G p) (members-keep f (drop n (members-of f F)) F)) (trans (find-drop-other n p (members-of f F) d) (trans (Z f p) (cong (which f) (sym (find-drop-other n p T d)))))
    by (inr c)    (inl refl) = trans (cong (λ G → find G p) (members-keep-other f k (drop n (members-of f F)) F c)) (trans (Z k p) (trans (cong (which k) e) (trans (cong only (apart-names f k c)) (cong (which k) (sym (find-drop n T))))))
    by (inr c)    (inr d)    = trans (cong (λ G → find G p) (members-keep-other f k (drop n (members-of f F)) F c)) (trans (Z k p) (cong (which k) (sym (find-drop-other n p T d))))

  -- A session that gets another index stays in its family.
  changed-fits : (n : Path) (M M′ : Member A) → find T n ≡ just M → Member.family M′ ≡ Member.family M → Fits F (put n M′ T)
  changed-fits n M M′ e h k p = by (same-path? n p)
    where
    by : (n ≡ p) ⊎ (n ≡ p → ⊥) → find (members-of k F) p ≡ which k (find (put n M′ T) p)
    by (inl refl) = trans (Z k n) (trans (cong (which k) e) (trans (cong (λ f → only (k == f)) (sym h)) (cong (which k) (sym (find-put n M′ T)))))
    by (inr d)    = trans (Z k p) (cong (which k) (sym (find-put-other n p M′ T d)))

  each-fits : (g : Member A → Member A) → ((M : Member A) → Member.family (g M) ≡ Member.family M) → Fits F (each-entry g T)
  each-fits g h k p = trans (Z k p) (trans (by (find T p)) (cong (which k) (sym (find-each g T p))))
    where
    by : (x : Maybe (Member A)) → which k x ≡ which k (map-maybe g x)
    by nothing  = refl
    by (just M) = cong (λ f → only (k == f)) (sym (h M))

------------------------------------------------------------------------
-- 4. No empty group is kept, and none is deeper than the names need.

Tidy : Nat → Index Group → Set
Tidy d F = (f : Nat) (G : Group) → find F (path f) ≡ just G → Neat d G × (1 ≤ entries G)

private
  just-is : {x y : E} → just x ≡ just y → x ≡ y
  just-is {x = x} e = cong (λ { nothing → x ; (just y) → y }) e

  neat-leaf : (d : Nat) → Neat d (leaf {⊤})
  neat-leaf zero    = tt
  neat-leaf (suc d) = tt

members-neat : (d f : Nat) (F : Index Group) → Tidy d F → Neat d (members-of f F)
members-neat d f F Y with find F (path f) | Y f
... | nothing | _ = neat-leaf d
... | just G  | y = fst (y G refl)

private
  put-tidy : (d f : Nat) (G : Group) (F : Index Group) → Tidy d F → Neat d G → 1 ≤ entries G → Tidy d (put (path f) G F)
  put-tidy d f G F Y N O k H e = by (same-name? f k)
    where
    by : (f ≡ k) ⊎ (path f ≡ path k → ⊥) → Neat d H × (1 ≤ entries H)
    by (inl refl) = subst (λ H → Neat d H × (1 ≤ entries H)) (just-is (trans (sym (find-put (path f) G F)) e)) (N , O)
    by (inr c)    = Y k H (trans (sym (find-put-other (path f) (path k) G F c)) e)

  drop-tidy : (d f : Nat) (F : Index Group) → Tidy d F → Tidy d (drop (path f) F)
  drop-tidy d f F Y k H e = by (same-name? f k)
    where
    by : (f ≡ k) ⊎ (path f ≡ path k → ⊥) → Neat d H × (1 ≤ entries H)
    by (inl refl) = absurd (trans (sym (find-drop (path f) F)) e)
      where
      absurd : nothing ≡ just H → Neat d H × (1 ≤ entries H)
      absurd ()
    by (inr c)    = Y k H (trans (sym (find-drop-other (path f) (path k) F c)) e)

  keep-tidy : (d f : Nat) (G : Group) (F : Index Group) → Tidy d F → Neat d G → Tidy d (keep-group (path f) G F)
  keep-tidy d       f leaf           F Y N = drop-tidy d f F Y
  keep-tidy zero    f G@(node _ _ _) F Y N = put-tidy zero f G F Y N (fst N)
  keep-tidy (suc d) f G@(node _ _ _) F Y N = put-tidy (suc d) f G F Y N (fst N)

join-tidy : (d f n : Nat) (F : Index Group) → n ≤ greatest d → Tidy d F → Tidy d (join f n F)
join-tidy d f n F l Y = put-tidy d f _ F Y (put-neat d (path n) tt (members-of f F) (path-short d n l) (members-neat d f F Y))
  (subst (1 ≤_) (sym (total-put (λ _ → 1) (path n) tt (members-of f F))) tt)

leave-tidy : (d f : Nat) (n : Path) (F : Index Group) → Tidy d F → Tidy d (leave f n F)
leave-tidy d f n F Y with find (members-of f F) n
... | nothing = Y
... | just tt = keep-tidy d f (drop n (members-of f F)) F Y (drop-neat d n (members-of f F) (members-neat d f F Y))
