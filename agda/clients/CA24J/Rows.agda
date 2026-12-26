{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24J, what is needed of CA22I's `final`, the number of assignments that win in the end.
-- It is a sum over the two sides of an open split. For a block it is everything if each fitting
-- row passes the guards, and nothing if no fitting row does.
module CA24J.Rows where

open import Kics.Base
open import Kics.Bag using (to ; from ; sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided ; search ; status ; Exhausted ; _≤_ ; ≤-refl ; height ; exhausts ; sameID ; max ; max-≤ ; ≤-suc)
open import CA14C.Program
open import CA14C.Paths using (select-in ; rows-in)
open import CA14C.Project using (size)
open import CA18D.Word
open import CA18D.Paths using (consistent≅)
open import CA19B.Told using (solved ; solved-models)
open import CA19B.Plan using (Plan ; block ; split ; tree)
open import CA19B.Table using (unguarded ; how-many)
open import CA20C.Ends using (End ; ends ; endsC ; step)
open import CA20C.Assign
open import CA20C.Partition using (Covers ; CoversC)
open import CA20C.Order using (assignments)
open import CA22I.Bounds using (two^ ; plain) renaming (interval to by-ends ; least to least-of)
open import CA22I.Bounds using (Marked ; sure ; weight)
open import CA22I.Exact using (final ; wins ; succeeds ; two^-power ; in-interval ; settled)

private variable
  A B : Set

------------------------------------------------------------------------
-- Numbers

plus : {a a′ b b′ : Nat} → a ≡ a′ → b ≡ b′ → a + b ≡ a′ + b′
plus refl refl = refl

+-zero : (a : Nat) → a + 0 ≡ a
+-zero zero    = refl
+-zero (suc a) = cong suc (+-zero a)

+-assoc : (a b c : Nat) → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

+-comm : (a b : Nat) → a + b ≡ b + a
+-comm zero    b = sym (+-zero b)
+-comm (suc a) b = trans (cong suc (+-comm a b)) (sym (+-suc b a))
  where
  +-suc : (a b : Nat) → a + suc b ≡ suc (a + b)
  +-suc zero    b = refl
  +-suc (suc a) b = cong suc (+-suc a b)

≤-trans : (a b c : Nat) → a ≤ b → b ≤ c → a ≤ c
≤-trans zero    b       c       p q = tt
≤-trans (suc a) (suc b) (suc c) p q = ≤-trans a b c p q

≤-same : {a b : Nat} → a ≡ b → a ≤ b
≤-same {a} refl = ≤-refl a

≤-both : (a b : Nat) → a ≤ b → b ≤ a → a ≡ b
≤-both zero    zero    p q = refl
≤-both (suc a) (suc b) p q = cong suc (≤-both a b p q)

≤-plus : (a b c d : Nat) → a ≤ b → c ≤ d → a + c ≤ b + d
≤-plus zero    zero    c d p q = q
≤-plus zero    (suc b) c d p q = ≤-suc c (b + d) (≤-plus zero b c d tt q)
≤-plus (suc a) (suc b) c d p q = ≤-plus a b c d p q

private
  ≤-max : (a b : Nat) → (a ≤ max a b) × (b ≤ max a b)
  ≤-max a b = max-≤ a b (max a b) (≤-refl (max a b))

------------------------------------------------------------------------
-- 1. The two sides of an open split

private
  least-++ : (m : Nat) (ws : Keys m) (δ : Decisions) (es fs : List (End A)) → least-of m ws δ (plain (es ++ fs)) ≡ least-of m ws δ (plain es) + least-of m ws δ (plain fs)
  least-++ m ws δ []       fs = refl
  least-++ m ws δ (e ∷ es) fs = trans (cong (sure (snd e) (weight m ws δ e) +_) (least-++ m ws δ es fs)) (sym (+-assoc (sure (snd e) (weight m ws δ e)) _ _))

  least-step : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (b : Bool) (es : List (End A)) → least-of m ws δ (plain (map (step i b) es)) ≡ least-of m ws ((i , b) ∷ δ) (plain es)
  least-step m ws δ i b []       = refl
  least-step m ws δ i b (e ∷ es) = cong (sure (snd e) (weight m ws ((i , b) ∷ δ) e) +_) (least-step m ws δ i b es)

-- An exhausted search reaches the final number.
reached : (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) → Covers m ws δ t → Exhausted (status (search f δ t)) → final m ws δ t ≡ fst (by-ends m ws f δ t)
reached m ws f δ t c x = let a , b = in-interval m ws f δ t c in
  ≤-both (final m ws δ t) _ (≤-trans (final m ws δ t) _ _ b (≤-same (sym (settled m ws f δ t x)))) a

final-open : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ nothing → Named m ws i → Covers m ws ((i , false) ∷ δ) l → Covers m ws ((i , true) ∷ δ) r
           → final m ws δ (choice i l r) ≡ final m ws ((i , false) ∷ δ) l + final m ws ((i , true) ∷ δ) r
final-open {A} m ws δ i l r u n c d = trans (reached m ws (suc F) δ (choice i l r) (subst (λ o → CoversC o m ws δ i l r) (sym u) (n , c , d)) (exhausts (suc F) δ (choice i l r) (≤-refl F)))
  (trans (cong (λ o → least-of m ws δ (plain (endsC o (suc F) δ i l r))) u) (trans (least-++ m ws δ (map (step i false) (ends F _ l)) _)
    (plus (trans (least-step m ws δ i false (ends F _ l)) (sym (reached m ws F _ l c (exhausts F _ l (fst (≤-max (height l) (height r)))))))
          (trans (least-step m ws δ i true (ends F _ r)) (sym (reached m ws F _ r d (exhausts F _ r (snd (≤-max (height l) (height r))))))))))
  where
  F = max (height l) (height r)

-- At a decided key only one side counts.
final-left : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just false → Covers m ws δ l → final m ws δ (choice i l r) ≡ final m ws δ l
final-left m ws δ i l r u c = trans (reached m ws F δ (choice i l r) (subst (λ o → CoversC o m ws δ i l r) (sym u) c) (exhausts F δ (choice i l r) (≤-refl F)))
  (trans (cong (λ o → least-of m ws δ (plain (endsC o F δ i l r))) u) (sym (reached m ws F δ l c (exhausts F δ l (≤-suc (height l) _ (fst (≤-max (height l) (height r))))))))
  where
  F = suc (max (height l) (height r))

final-right : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) (l r : Tree A) → decided i δ ≡ just true → Covers m ws δ r → final m ws δ (choice i l r) ≡ final m ws δ r
final-right m ws δ i l r u c = trans (reached m ws F δ (choice i l r) (subst (λ o → CoversC o m ws δ i l r) (sym u) c) (exhausts F δ (choice i l r) (≤-refl F)))
  (trans (cong (λ o → least-of m ws δ (plain (endsC o F δ i l r))) u) (sym (reached m ws F δ r c (exhausts F δ r (≤-suc (height r) _ (snd (≤-max (height l) (height r))))))))
  where
  F = suc (max (height l) (height r))

------------------------------------------------------------------------
-- 2. All assignments, some of them, none of them

size-all : (m : Nat) (ws : Keys m) (δ : Decisions) → size (assignments m ws δ) ≡ two^ (need m δ ws)
size-all m ws δ = trans (how-many m ws δ []) (sym (two^-power (need m δ ws)))

in-all : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) → ρ ∈ assignments m ws δ → Consistent m δ ws ρ
in-all m ws δ ρ i = to (consistent≅ m δ ws ρ) (snd (to (select-in _ (rows m) ρ) (subst (ρ ∈_) (unguarded m δ ws) i)))

all-in : (m : Nat) (ws : Keys m) (δ : Decisions) (ρ : Bits m) → Consistent m δ ws ρ → ρ ∈ assignments m ws δ
all-in m ws δ ρ c = subst (ρ ∈_) (sym (unguarded m δ ws)) (from (select-in _ (rows m) ρ) (from (rows-in m ρ) tt , from (consistent≅ m δ ws ρ) c))

private
  kept : (b : Bool) (x : A) (xs : List A) → size (keep-if b x xs) ≤ suc (size xs)
  kept true  x xs = ≤-refl (size xs)
  kept false x xs = ≤-suc (size xs) (size xs) (≤-refl (size xs))

  passing-≤ : (p : A → Bool) (xs : List A) → size (select p xs) ≤ size xs
  passing-≤ p []       = tt
  passing-≤ p (x ∷ xs) = ≤-trans (size (select p (x ∷ xs))) (suc (size (select p xs))) (suc (size xs)) (kept (p x) x (select p xs)) (passing-≤ p xs)

  passing-all : (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ true) → size (select p xs) ≡ size xs
  passing-all p []       h = refl
  passing-all p (x ∷ xs) h = trans (cong (λ b → size (keep-if b x (select p xs))) (h x (inl refl))) (cong suc (passing-all p xs λ y m → h y (inr m)))

  passing-none : (p : A → Bool) (xs : List A) → ((x : A) → x ∈ xs → p x ≡ false) → size (select p xs) ≡ 0
  passing-none p []       h = refl
  passing-none p (x ∷ xs) h = trans (cong (λ b → size (keep-if b x (select p xs))) (h x (inl refl))) (passing-none p xs λ y m → h y (inr m))

  too-many : (n : Nat) → suc n ≤ n → ⊥
  too-many (suc n) p = too-many n p

  -- If as many pass as there are, each one passes.
  none-missing : (p : A → Bool) (xs : List A) → size (select p xs) ≡ size xs → (x : A) → x ∈ xs → p x ≡ true
  none-missing p []       e x ()
  none-missing p (y ∷ xs) e x m = go (p y) refl m
    where
    go : (b : Bool) → p y ≡ b → x ∈ (y ∷ xs) → p x ≡ true
    go true  u (inl s) = subst (λ x → p x ≡ true) s u
    go true  u (inr m) = none-missing p xs (cong less-one (trans (sym (cong (λ b → size (keep-if b y (select p xs))) u)) e)) x m
      where
      less-one : Nat → Nat
      less-one zero    = zero
      less-one (suc a) = a
    go false u m       = ⊥-elim (too-many (size xs) (subst (_≤ size xs) (trans (sym (cong (λ b → size (keep-if b y (select p xs))) u)) e) (passing-≤ p xs)))

final-≤ : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → final m ws δ t ≤ two^ (need m δ ws)
final-≤ m ws δ t = subst (final m ws δ t ≤_) (size-all m ws δ) (passing-≤ (wins m ws δ t) (assignments m ws δ))

-- The two sides of an open requested key share the assignments.
halves : (m : Nat) (ws : Keys m) (δ : Decisions) (i : ID) → decided i δ ≡ nothing → Named m ws i → two^ (need m ((i , false) ∷ δ) ws) + two^ (need m ((i , true) ∷ δ) ws) ≡ two^ (need m δ ws)
halves m ws δ i u n = trans (sym (plus (won _) (won _))) (trans (sym (final-open m ws δ i (ret tt) (ret tt) u n tt tt)) (trans (passing-all _ (assignments m ws δ) λ ρ _ → either (assigned m ws δ ρ i)) (size-all m ws δ)))
  where
  won : (δ : Decisions) → final m ws δ (ret tt) ≡ two^ (need m δ ws)
  won δ = trans (passing-all _ (assignments m ws δ) λ _ _ → refl) (size-all m ws δ)
  either : (b : Bool) → succeeds (side b (just tt) (just tt)) ≡ true
  either true  = refl
  either false = refl

------------------------------------------------------------------------
-- 3. A block: an assignment wins exactly if the row that it draws passes the guards.

private
  succeeds-if : (b : Bool) (v : A) → succeeds (if-holds b v) ≡ b
  succeeds-if true  v = refl
  succeeds-if false v = refl

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) where

  drawn-by : Bits m → Bits n
  drawn-by ρ = draws n (assigned m ws δ ρ) ks

  wins-block : (ρ : Bits m) → wins m ws δ (tree (block n ks gs g)) ρ ≡ satisfies n gs (drawn-by ρ)
  wins-block ρ = trans (cong succeeds (runs-tree (assigned m ws δ ρ) (block n ks gs g))) (succeeds-if (satisfies n gs (drawn-by ρ)) _)

-- An assignment draws a row that fits.
draws-consistent : (n : Nat) (δ : Decisions) (α : ID → Bool) (ks : Keys n) → Respects α δ → Consistent n δ ks (draws n α ks)
draws-consistent n δ α ks h = bits n ks , same-keys n ks
  where
  bits : (n : Nat) (ks : Keys n) → Presets n δ ks (draws n α ks)
  bits zero    _        = tt
  bits (suc n) (i , is) = here (decided i δ) (h i) , bits n is
    where
    here : (c : Maybe Bool) → ((b : Bool) → c ≡ just b → α i ≡ b) → Preset c (α i)
    here nothing  k = tt
    here (just b) k = sym (k b refl)
  others : (n : Nat) (i : ID) (ks : Keys n) → Alias n i (α i) ks (draws n α ks)
  others zero    i _        = tt
  others (suc n) i (j , js) = here (sameID j i) refl , others n i js
    where
    here : (b : Bool) → sameID j i ≡ b → Same b (α i) (α j)
    here true  e = cong α (sym (sameID-sound j i e))
    here false e = tt
  same-keys : (n : Nat) (ks : Keys n) → Aliases n ks (draws n α ks)
  same-keys zero    _        = tt
  same-keys (suc n) (i , is) = others n i is , same-keys n is

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (gs : Guards n) (g : Bits n → A) where

  private
    fits : (ρ : Bits m) → ρ ∈ assignments m ws δ → Consistent n δ ks (drawn-by m ws δ n ks gs g ρ)
    fits ρ i = draws-consistent n δ (assigned m ws δ ρ) ks (assigned-respects m ws δ ρ (in-all m ws δ ρ i))

  all-win : ((σ : Bits n) → Consistent n δ ks σ → satisfies n gs σ ≡ true) → final m ws δ (tree (block n ks gs g)) ≡ two^ (need m δ ws)
  all-win h = trans (passing-all _ (assignments m ws δ) λ ρ i → trans (wins-block m ws δ n ks gs g ρ) (h _ (fits ρ i))) (size-all m ws δ)

  none-wins : ((σ : Bits n) → Consistent n δ ks σ → satisfies n gs σ ≡ false) → final m ws δ (tree (block n ks gs g)) ≡ 0
  none-wins h = passing-none _ (assignments m ws δ) λ ρ i → trans (wins-block m ws δ n ks gs g ρ) (h _ (fits ρ i))

------------------------------------------------------------------------
-- 4. The other way: each fitting row is drawn by some assignment, if the request names the
-- open keys of the block. So if all assignments win, every fitting row passes.

private
  look-draws : (m : Nat) (α : ID → Bool) (ws : Keys m) (x : Var m) → look m (draws m α ws) x ≡ α (key-at m ws x)
  look-draws (suc m) α (i , is) (inl _) = refl
  look-draws (suc m) α (i , is) (inr x) = look-draws m α is x

  drawn-is : (n : Nat) (α : ID → Bool) (ks : Keys n) (σ : Bits n) → ((x : Var n) → α (key-at n ks x) ≡ look n σ x) → draws n α ks ≡ σ
  drawn-is zero    α _        _       h = refl
  drawn-is (suc n) α (i , is) (b , σ) h = pair (h (inl tt)) (drawn-is n α is σ λ x → h (inr x))
    where
    pair : {b c : Bool} {ρ τ : Bits n} → b ≡ c → ρ ≡ τ → (b , ρ) ≡ (c , τ)
    pair refl refl = refl

  alias-at : (n : Nat) (i : ID) (b : Bool) (ks : Keys n) (σ : Bits n) → Alias n i b ks σ → (x : Var n) → key-at n ks x ≡ i → look n σ x ≡ b
  alias-at (suc n) i b (j , js) (c , σ) (s , _) (inl _) refl = sym (subst (λ t → Same t b c) (sameID-self j) s)
  alias-at (suc n) i b (j , js) (c , σ) (_ , h) (inr x) e    = alias-at n i b js σ h x e

  one-key : (n : Nat) (ks : Keys n) (σ : Bits n) → Aliases n ks σ → (x y : Var n) → key-at n ks x ≡ key-at n ks y → look n σ x ≡ look n σ y
  one-key (suc n) (i , is) (b , σ) a       (inl _) (inl _) e = refl
  one-key (suc n) (i , is) (b , σ) (a , _) (inl _) (inr y) e = sym (alias-at n i b is σ a y (sym e))
  one-key (suc n) (i , is) (b , σ) (a , _) (inr x) (inl _) e = alias-at n i b is σ a x e
  one-key (suc n) (i , is) (b , σ) (_ , q) (inr x) (inr y) e = one-key n is σ q x y e

-- Every open key of the block is requested.
Requests : (m : Nat) → Keys m → Decisions → (n : Nat) → Keys n → Set
Requests m ws δ n ks = (x : Var n) → Named m ws (key-at n ks x) ⊎ (shut δ (key-at n ks x) ≡ true)

module _ (m : Nat) (ws : Keys m) (δ : Decisions) (n : Nat) (ks : Keys n) (q : Requests m ws δ n ks) where

  extended : (σ : Bits n) → Consistent n δ ks σ → Σ (Bits m) λ ρ → Consistent m δ ws ρ × (draws n (assigned m ws δ ρ) ks ≡ σ)
  extended σ c = ρ , d , drawn-is n (assigned m ws δ ρ) ks σ λ x → at x (q x)
    where
    β = assigned n ks δ σ
    ρ = draws m β ws
    d : Consistent m δ ws ρ
    d = draws-consistent m δ β ws (assigned-respects n ks δ σ c)
    own-bit : (x : Var n) → β (key-at n ks x) ≡ look n σ x
    own-bit x = let (y , k) , e = assigned-named n ks δ σ (key-at n ks x) (x , refl) in trans e (one-key n ks σ (snd c) y x k)
    decided-bit : (x : Var n) (o : Maybe Bool) → decided (key-at n ks x) δ ≡ o → known o ≡ true → assigned m ws δ ρ (key-at n ks x) ≡ look n σ x
    decided-bit x (just b) u _ = trans (assigned-respects m ws δ ρ d (key-at n ks x) b u) (sym (bit-there n δ ks σ (key-at n ks x) b u c x refl))
    at : (x : Var n) → Named m ws (key-at n ks x) ⊎ (shut δ (key-at n ks x) ≡ true) → assigned m ws δ ρ (key-at n ks x) ≡ look n σ x
    at x (inl k) = let (y , e) , v = assigned-named m ws δ ρ (key-at n ks x) k in trans v (trans (look-draws m β ws y) (trans (cong β e) (own-bit x)))
    at x (inr s) = decided-bit x (decided (key-at n ks x) δ) refl s

  if-all-win : (gs : Guards n) (g : Bits n → A) → final m ws δ (tree (block n ks gs g)) ≡ two^ (need m δ ws) → (σ : Bits n) → Consistent n δ ks σ → satisfies n gs σ ≡ true
  if-all-win gs g e σ c = let ρ , d , s = extended σ c in
    trans (cong (satisfies n gs) (sym s)) (trans (sym (wins-block m ws δ n ks gs g ρ)) (none-missing _ (assignments m ws δ) (trans e (sym (size-all m ws δ))) ρ (all-in m ws δ ρ d)))

------------------------------------------------------------------------
-- 5. The rows that the store gives

in-solved : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (σ : Bits n) → Consistent n δ ks σ → satisfies n gs σ ≡ true → σ ∈ solved n δ ks gs
in-solved n δ ks gs σ c s = subst (σ ∈_) (sym (solved-models n δ ks gs))
  (from (select-in (consistent n δ ks) (models n gs) σ) (from (select-in (satisfies n gs) (rows n) σ) (from (rows-in n σ) tt , s) , from (consistent≅ n δ ks σ) c))

of-solved : (n : Nat) (δ : Decisions) (ks : Keys n) (gs : Guards n) (σ : Bits n) → σ ∈ solved n δ ks gs → Consistent n δ ks σ × (satisfies n gs σ ≡ true)
of-solved n δ ks gs σ q = to (consistent≅ n δ ks σ) (snd a) , snd (to (select-in (satisfies n gs) (rows n) σ) (fst a))
  where a = to (select-in (consistent n δ ks) (models n gs) σ) (subst (σ ∈_) (solved-models n δ ks gs) q)
