{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18C, one region: a row is in the translated answer exactly if it is in the region
-- of the path, before and after the caller's conditions. And the list read out is that of
-- CA15B, in its order.
module CA18C.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst; each)
open import CA13H.Language using (Var; Val; look; Atom; _is_; _≐_; _≢_; Sat; Problem; All; _⇔_)
open import CA13H.Store using (Form; val; Store; In; Defined; xor)
open import CA13H.Brute using (sift; passes; passes-all; same) renaming (put to choose)
open import CA13H.Enumerate using (listed; extend)
open import CA15B.Program using (Bits; at; Partial; Has; Extends) renaming (Var to Bit)
import CA15B.Count as Count
open Count using (fill)
open import CA15D.Rows using (Row; read; map; only)
open import CA15D.Answer using (Answer; refine; view; older-all) renaming (one to selected)
open import CA15D.Exact using (Instance; Instance?; refined; occupied; older-read; pair≡)
open import CA15D.Listed using (readout; readout?; refine-lists; view-lists)
open import CA18C.Spec
open import CA18C.Regions

private
  variable
    A B C : Set

  map-map : (f : B → C) (g : A → B) (xs : List A) → map f (map g xs) ≡ map (λ x → f (g x)) xs
  map-map f g []       = refl
  map-map f g (x ∷ xs) = cong (f (g x) ∷_) (map-map f g xs)

  map-cong : (f g : A → B) → ((x : A) → f x ≡ g x) → (xs : List A) → map f xs ≡ map g xs
  map-cong f g h []       = refl
  map-cong f g h (x ∷ xs) = trans (cong (_∷ map f xs) (h x)) (cong (g x ∷_) (map-cong f g h xs))

  map-++ : (f : A → B) (xs ys : List A) → map f (xs ++ ys) ≡ map f xs ++ map f ys
  map-++ f []       ys = refl
  map-++ f (x ∷ xs) ys = cong (f x ∷_) (map-++ f xs ys)

  each-++ : (xs ys : List A) (f : A → List B) → each (xs ++ ys) f ≡ each xs f ++ each ys f
  each-++ []       ys f = refl
  each-++ (x ∷ xs) ys f = trans (cong (f x ++_) (each-++ xs ys f)) (sym (assoc (f x) (each xs f) (each ys f)))
    where
    assoc : (xs ys zs : List B) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
    assoc []       ys zs = refl
    assoc (x ∷ xs) ys zs = cong (x ∷_) (assoc xs ys zs)

  _++≡_ : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  refl ++≡ refl = refl

------------------------------------------------------------------------
-- A row of CA15B as a valuation of CA13H, and back

old : (n : Nat) → Bool → Val n → Val (suc n)
old zero    b ω       = tt , b
old (suc n) b (ω , c) = old n b ω , c

valuation : (n : Nat) → Bits n → Val n
valuation zero    _       = tt
valuation (suc n) (b , ρ) = old n b (valuation n ρ)

parted : (n : Nat) → Val (suc n) → Bool × Val n
parted zero    (_ , b) = b , tt
parted (suc n) (ω , c) = fst (parted n ω) , (snd (parted n ω) , c)

bits : (n : Nat) → Val n → Bits n
bits zero    _ = tt
bits (suc n) ω = fst (parted n ω) , bits n (snd (parted n ω))

parted-old : (n : Nat) (b : Bool) (ω : Val n) → parted n (old n b ω) ≡ (b , ω)
parted-old zero    b ω       = refl
parted-old (suc n) b (ω , c) = cong (λ p → fst p , (snd p , c)) (parted-old n b ω)

old-parted : (n : Nat) (ω : Val (suc n)) → old n (fst (parted n ω)) (snd (parted n ω)) ≡ ω
old-parted zero    ω       = refl
old-parted (suc n) (ω , c) = cong (_, c) (old-parted n ω)

bits-valuation : (n : Nat) (ρ : Bits n) → bits n (valuation n ρ) ≡ ρ
bits-valuation zero    ρ       = refl
bits-valuation (suc n) (b , ρ) = trans (cong (λ p → fst p , bits n (snd p)) (parted-old n b (valuation n ρ))) (cong (b ,_) (bits-valuation n ρ))

valuation-bits : (n : Nat) (ω : Val n) → valuation n (bits n ω) ≡ ω
valuation-bits zero    ω = refl
valuation-bits (suc n) ω = trans (cong (old n (fst (parted n ω))) (valuation-bits n (snd (parted n ω)))) (old-parted n ω)

look-embed : (n : Nat) (b : Bool) (ω : Val n) (x : Var n) → look (suc n) (old n b ω) (embed n x) ≡ look n ω x
look-embed (suc n) b (ω , c) (inl _) = refl
look-embed (suc n) b (ω , c) (inr x) = look-embed n b ω x

look-oldest : (n : Nat) (b : Bool) (ω : Val n) → look (suc n) (old n b ω) (oldest n) ≡ b
look-oldest zero    b ω       = refl
look-oldest (suc n) b (ω , c) = look-oldest n b ω

look-place : (n : Nat) (i : Bit n) (ρ : Bits n) → look n (valuation n ρ) (place n i) ≡ at n i ρ
look-place (suc n) (inl _) (b , ρ) = look-oldest n b (valuation n ρ)
look-place (suc n) (inr i) (b , ρ) = trans (look-embed n b (valuation n ρ) (place n i)) (look-place n i ρ)

val-embed : (n : Nat) (b : Bool) (ω : Val n) (f : Form n) → val (suc n) (old n b ω) (embed-form n f) ≡ val n ω f
val-embed n b ω (p , nothing) = refl
val-embed n b ω (p , just x)  = cong (xor p) (look-embed n b ω x)

xor-flipped : (p b : Bool) → xor p b ≡ flipped p b
xor-flipped true  true  = refl
xor-flipped true  false = refl
xor-flipped false b     = refl

form-shows : (n : Nat) (s : Shows n) (ρ : Bits n) → val n (valuation n ρ) (form n s) ≡ shows n s ρ
form-shows n (p , nothing) ρ = refl
form-shows n (p , just i)  ρ = trans (cong (xor p) (look-place n i ρ)) (xor-flipped p (at n i ρ))

------------------------------------------------------------------------
-- The store has exactly the rows of the region

in-below : (n : Nat) (m : Maybe Bool) (σ : Store n) (b : Bool) (ω : Val n) → In (suc n) (old n b ω) (below n m σ) ⇔ (Has m b × In n ω σ)
in-below zero    nothing  σ       b ω       = (λ _ → tt , tt) , λ _ → tt , tt
in-below zero    (just c) σ       b ω       = (λ { (_ , e) → sym e , tt }) , λ { (e , _) → tt , sym e }
in-below (suc n) m        (σ , d) b (ω , c) = let f , g = in-below n m σ b ω ; f′ , g′ = def d in
  (λ { (i , e) → let h , j = f i in h , (j , f′ e) }) , λ { (h , (j , e)) → g (h , j) , g′ e }
  where
  def : (d : Maybe (Form n)) → Defined (suc n) (old n b ω) c (embed-def n d) ⇔ Defined n ω c d
  def nothing  = (λ e → e) , λ e → e
  def (just f) = (λ e → trans e (val-embed n b ω f)) , λ e → trans e (sym (val-embed n b ω f))

in-region : (n : Nat) (σ : Partial n) (ρ : Bits n) → In n (valuation n ρ) (region n σ) ⇔ Extends n σ ρ
in-region zero    σ       ρ       = (λ _ → tt) , λ _ → tt
in-region (suc n) (m , σ) (b , ρ) = let f , g = in-below n m (region n σ) b (valuation n ρ) ; f′ , g′ = in-region n σ ρ in
  (λ i → let h , j = f i in h , f′ j) , λ { (h , e) → g (h , g′ e) }

-- Read out, it gives the rows in the order of CA15B.
private
  with-old : (n : Nat) → Maybe Bool → List (Val n) → List (Val (suc n))
  with-old n nothing  xs = map (old n false) xs ++ map (old n true) xs
  with-old n (just b) xs = map (old n b) xs

  side : (n : Nat) (b : Bool) (d : Maybe (Form n)) (xs : List (Val n))
       → each (map (old n b) xs) (extend (suc n) (embed-def n d)) ≡ map (old (suc n) b) (each xs (extend n d))
  side n b d []       = refl
  side n b d (ω ∷ xs) = trans (one d ++≡ side n b d xs) (sym (map-++ (old (suc n) b) (extend n d ω) _))
    where
    one : (d : Maybe (Form n)) → extend (suc n) (embed-def n d) (old n b ω) ≡ map (old (suc n) b) (extend n d ω)
    one nothing  = refl
    one (just f) = cong (λ c → (old n b ω , c) ∷ []) (val-embed n b ω f)

listed-below : (n : Nat) (m : Maybe Bool) (σ : Store n) → listed (suc n) (below n m σ) ≡ with-old n m (listed n σ)
listed-below zero    nothing  σ       = refl
listed-below zero    (just b) σ       = refl
listed-below (suc n) m        (σ , d) = trans (cong (λ xs → each xs (extend (suc n) (embed-def n d))) (listed-below n m σ)) (go m)
  where
  go : (m : Maybe Bool) → each (with-old n m (listed n σ)) (extend (suc n) (embed-def n d)) ≡ with-old (suc n) m (each (listed n σ) (extend n d))
  go (just b) = side n b d (listed n σ)
  go nothing  = trans (each-++ (map (old n false) (listed n σ)) _ _) (side n false d (listed n σ) ++≡ side n true d (listed n σ))

private
  -- CA15B and CA15D have each their own `map`.
  same-map : (f : A → B) (xs : List A) → Count.map f xs ≡ map f xs
  same-map f []       = refl
  same-map f (x ∷ xs) = cong (f x ∷_) (same-map f xs)

region-listed : (n : Nat) (σ : Partial n) → listed n (region n σ) ≡ map (valuation n) (fill n σ)
region-listed zero    σ       = refl
region-listed (suc n) (m , σ) = trans (listed-below n m (region n σ)) (trans (cong (with-old n m) (region-listed n σ)) (go m))
  where
  part : (b : Bool) → map (old n b) (map (valuation n) (fill n σ)) ≡ map (valuation (suc n)) (Count.map (b ,_) (fill n σ))
  part b = trans (map-map _ _ (fill n σ)) (sym (trans (cong (map (valuation (suc n))) (same-map (b ,_) (fill n σ))) (map-map _ _ (fill n σ))))
  go : (m : Maybe Bool) → with-old n m (map (valuation n) (fill n σ)) ≡ map (valuation (suc n)) (fill (suc n) (m , σ))
  go (just b) = part b
  go nothing  = trans (part false ++≡ part true) (sym (map-++ (valuation (suc n)) (Count.map (false ,_) (fill n σ)) _))

------------------------------------------------------------------------
-- The answer shows the visible bits on top of the whole row

beside : (n k : Nat) → Val k → Val n → Val (k + n)
beside n zero    v       ω = ω
beside n (suc k) (v , b) ω = beside n k v ω , b

top-part : (n k : Nat) → Val (k + n) → Val k
top-part n zero    w       = tt
top-part n (suc k) (w , b) = top-part n k w , b

bottom : (n k : Nat) → Val (k + n) → Val n
bottom n zero    w       = w
bottom n (suc k) (w , _) = bottom n k w

top-beside : (n k : Nat) (v : Val k) (ω : Val n) → top-part n k (beside n k v ω) ≡ v
top-beside n zero    v       ω = refl
top-beside n (suc k) (v , b) ω = cong (_, b) (top-beside n k v ω)

bottom-beside : (n k : Nat) (v : Val k) (ω : Val n) → bottom n k (beside n k v ω) ≡ ω
bottom-beside n zero    v       ω = refl
bottom-beside n (suc k) (v , b) ω = bottom-beside n k v ω

itself-read : (n : Nat) (ω : Val n) → read n n (itself n) ω ≡ ω
itself-read zero    ω       = refl
itself-read (suc n) (ω , b) = pair≡ (trans (older-read n (itself n) ω b) (itself-read n ω)) refl

shown-read : (n k : Nat) (s : Shown n k) (ρ : Bits n) → read n (k + n) (all-shown n k s) (valuation n ρ) ≡ beside n k (seen-under n k s ρ) (valuation n ρ)
shown-read n zero    s       ρ = itself-read n (valuation n ρ)
shown-read n (suc k) (s , f) ρ = pair≡ (shown-read n k s ρ) (form-shows n f ρ)

tops-read : (n k : Nat) (w : Val (k + n)) → read (k + n) k (tops n k) w ≡ top-part n k w
tops-read n zero    w       = refl
tops-read n (suc k) (w , b) = pair≡ (trans (older-read k (tops n k) w b) (tops-read n k w)) refl

look-top : (n k : Nat) (x : Var k) (w : Val (k + n)) → look (k + n) w (top-var n k x) ≡ look k (top-part n k w) x
look-top n (suc k) (inl _) (w , b) = refl
look-top n (suc k) (inr x) (w , b) = look-top n k x w

-- A condition on visible bits means the same on the whole.
sat-top : (n k : Nat) (c : Atom k) (w : Val (k + n)) → Sat (k + n) w (on-top n k c) ⇔ Sat k (top-part n k w) c
sat-top n k (x is b) w = subst (_≡ b) (look-top n k x w) , subst (_≡ b) (sym (look-top n k x w))
sat-top n k (x ≐ y)  w = (λ e → trans (sym (look-top n k x w)) (trans e (look-top n k y w))) , λ e → trans (look-top n k x w) (trans e (sym (look-top n k y w)))
sat-top n k (x ≢ y)  w = (λ h e → h (trans (look-top n k x w) (trans e (sym (look-top n k y w))))) , λ h e → h (trans (sym (look-top n k x w)) (trans e (look-top n k y w)))

all-top : (n k : Nat) (cs : Problem k) (w : Val (k + n)) → All (k + n) w (map (on-top n k) cs) ⇔ All k (top-part n k w) cs
all-top n k []       w = (λ _ → tt) , λ _ → tt
all-top n k (c ∷ cs) w = let f , g = sat-top n k c w ; f′ , g′ = all-top n k cs w in (λ { (a , b) → f a , f′ b }) , λ { (a , b) → g a , g′ b }

passes-top : (n k : Nat) (c : Atom k) (w : Val (k + n)) → passes (k + n) (on-top n k c) w ≡ passes k c (top-part n k w)
passes-top n k (x is b) w = cong (λ a → same a b) (look-top n k x w)
passes-top n k (x ≐ y)  w = trans (cong (λ a → same a (look (k + n) w (top-var n k y))) (look-top n k x w)) (cong (same (look k (top-part n k w) x)) (look-top n k y w))
passes-top n k (x ≢ y)  w = cong CA13H.Brute.flip (passes-top n k (x ≐ y) w)

passes-all-top : (n k : Nat) (cs : Problem k) (w : Val (k + n)) → passes-all (k + n) (map (on-top n k) cs) w ≡ passes-all k cs (top-part n k w)
passes-all-top n k []       w = refl
passes-all-top n k (c ∷ cs) w = trans (cong (_&& passes-all (k + n) (map (on-top n k) cs) w) (passes-top n k c w)) (cong (passes k c (top-part n k w) &&_) (passes-all-top n k cs w))

------------------------------------------------------------------------
-- Conditions one after another, for any answer

restricted : {j : Nat} (cs : Problem j) (a : Answer j) (w : Val j) → Instance? (restrict cs a) w ⇔ (Instance a w × All j w cs)
restricted     []       a w = (λ i → i , tt) , fst
restricted {j} (c ∷ cs) a w = by (refine c a) (refined c a w)
  where
  by : (t : Maybe (Answer j)) → Instance? t w ⇔ (Instance a w × Sat j w c) → Instance? (restrict-rest cs t) w ⇔ (Instance a w × (Sat j w c × All j w cs))
  by nothing  (f , g) = (λ ()) , λ { (i , s , _) → g (i , s) }
  by (just b) (f , g) = let f′ , g′ = restricted cs b w in
    (λ x → let i , l = f′ x ; i′ , s = f i in i′ , (s , l)) , λ { (i , (s , l)) → g′ (g (i , s) , l) }

-- Refused exactly if no instance satisfies the conditions together.
refusal : {j : Nat} (cs : Problem j) (a : Answer j) → (restrict cs a ≡ nothing) ⇔ ((w : Val j) → Instance a w → All j w cs → ⊥)
refusal {j} cs a = (λ e w i l → subst (λ t → Instance? t w) e (snd (restricted cs a w) (i , l))) , λ h → empty (restrict cs a) λ w i → let i′ , l = fst (restricted cs a w) i in h w i′ l
  where
  empty : (t : Maybe (Answer j)) → ((w : Val j) → Instance? t w → ⊥) → t ≡ nothing
  empty nothing  h = refl
  empty (just b) h = ⊥-elim (h (selected b) (occupied b))

private
  sift-all : (xs : List A) → sift (λ _ → true) xs ≡ xs
  sift-all []       = refl
  sift-all (x ∷ xs) = cong (x ∷_) (sift-all xs)

  sift-sift : (P Q : A → Bool) (xs : List A) → sift Q (sift P xs) ≡ sift (λ x → P x && Q x) xs
  sift-sift P Q []       = refl
  sift-sift P Q (x ∷ xs) = by (P x)
    where
    by : (b : Bool) → sift Q (choose b x (sift P xs)) ≡ choose (b && Q x) x (sift (λ x → P x && Q x) xs)
    by true  = cong (choose (Q x) x) (sift-sift P Q xs)
    by false = sift-sift P Q xs

restrict-lists : {j : Nat} (cs : Problem j) (a : Answer j) → readout? (restrict cs a) ≡ sift (passes-all j cs) (readout a)
restrict-lists     []       a = sym (sift-all (readout a))
restrict-lists {j} (c ∷ cs) a = trans (by (refine c a)) (trans (cong (sift (passes-all j cs)) (refine-lists c a)) (sift-sift (passes j c) (passes-all j cs) (readout a)))
  where
  by : (t : Maybe (Answer j)) → readout? (restrict-rest cs t) ≡ sift (passes-all j cs) (readout? t)
  by nothing  = refl
  by (just b) = restrict-lists cs b

------------------------------------------------------------------------
-- Both directions of membership, for a region and after any number of conditions

member : (n k : Nat) (σ : Partial n) (s : Shown n k) (ρ : Bits n) (v : Val k)
       → Instance (translated n k σ s) (beside n k v (valuation n ρ)) ⇔ (Extends n σ ρ × (seen-under n k s ρ ≡ v))
member n k σ s ρ v = there , back
  where
  there : Instance (translated n k σ s) (beside n k v (valuation n ρ)) → Extends n σ ρ × (seen-under n k s ρ ≡ v)
  there (ω , i , e) = fst (in-region n σ ρ) (subst (λ ω → In n ω (region n σ)) same-row i) ,
    trans (sym (top-beside n k _ (valuation n ρ))) (trans (cong (top-part n k) (trans (sym (shown-read n k s ρ)) (trans (cong (read n (k + n) (all-shown n k s)) (sym same-row)) e))) (top-beside n k v _))
    where
    -- The answer shows the whole row, so its instance tells which valuation it is.
    self : read n (k + n) (all-shown n k s) ω ≡ beside n k (seen-under n k s (bits n ω)) ω
    self = subst (λ ω′ → read n (k + n) (all-shown n k s) ω′ ≡ beside n k (seen-under n k s (bits n ω)) ω′) (valuation-bits n ω) (shown-read n k s (bits n ω))
    same-row : ω ≡ valuation n ρ
    same-row = trans (sym (bottom-beside n k (seen-under n k s (bits n ω)) ω)) (trans (cong (bottom n k) (trans (sym self) e)) (bottom-beside n k v _))
  back : Extends n σ ρ × (seen-under n k s ρ ≡ v) → Instance (translated n k σ s) (beside n k v (valuation n ρ))
  back (x , e) = valuation n ρ , snd (in-region n σ ρ) x , trans (shown-read n k s ρ) (cong (λ v → beside n k v (valuation n ρ)) e)

member-restricted : (n k : Nat) (σ : Partial n) (s : Shown n k) (cs : Problem k) (ρ : Bits n) (v : Val k)
  → Instance? (restrict (map (on-top n k) cs) (translated n k σ s)) (beside n k v (valuation n ρ)) ⇔ (Extends n σ ρ × ((seen-under n k s ρ ≡ v) × All k v cs))
member-restricted n k σ s cs ρ v =
  let w = beside n k v (valuation n ρ)
      f , g = restricted (map (on-top n k) cs) (translated n k σ s) w
      f′ , g′ = member n k σ s ρ v
      f″ , g″ = all-top n k cs w
      e = top-beside n k v (valuation n ρ)
  in (λ i → let j , l = f i ; x , p = f′ j in x , (p , subst (λ v → All k v cs) e (f″ l))) ,
     λ { (x , (p , l)) → g (g′ (x , p) , g″ (subst (λ v → All k v cs) (sym e) l)) }

-- The projected answer can be narrowed instead: the rows are the visible parts.
projected : (n k : Nat) (cs : Problem k) (a : Answer (k + n))
          → readout? (restrict cs (project n k a)) ≡ map (top-part n k) (readout? (restrict (map (on-top n k) cs) a))
projected n k cs a = trans (restrict-lists cs (project n k a)) (trans (cong (sift (passes-all k cs)) (trans (view-lists (tops n k) a) (map-cong _ _ (tops-read n k) (readout a))))
  (trans (sift-map (readout a)) (cong (map (top-part n k)) (sym (restrict-lists (map (on-top n k) cs) a)))))
  where
  sift-map : (xs : List (Val (k + n))) → sift (passes-all k cs) (map (top-part n k) xs) ≡ map (top-part n k) (sift (passes-all (k + n) (map (on-top n k) cs)) xs)
  sift-map []       = refl
  sift-map (w ∷ xs) = trans (cong (λ b → choose b (top-part n k w) (sift (passes-all k cs) (map (top-part n k) xs))) (sym (passes-all-top n k cs w))) (by (passes-all (k + n) (map (on-top n k) cs) w))
    where
    by : (b : Bool) → choose b (top-part n k w) (sift (passes-all k cs) (map (top-part n k) xs)) ≡ map (top-part n k) (choose b w (sift (passes-all (k + n) (map (on-top n k) cs)) xs))
    by true  = cong (top-part n k w ∷_) (sift-map xs)
    by false = sift-map xs
