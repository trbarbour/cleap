{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA15D, the relation of an answer: which visible bits it can still have. Narrowing
-- is intersection, going on is composition of relations, and an answer always has an
-- instance. All of this holds for every answer, however it was made.
module CA15D.Exact where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import CA13H.Language
open import CA13H.Store
open import CA15D.Rows
open import CA15D.Answer

------------------------------------------------------------------------
-- The relation. One valuation of the private unknowns serves all components.

Instance : {k : Nat} → Answer k → Val k → Set
Instance {k} (answer n σ r) v = Σ (Val n) λ ω → In n ω σ × (read n k r ω ≡ v)

Instance? : {k : Nat} → Maybe (Answer k) → Val k → Set
Instance? nothing  v = ⊥
Instance? (just a) v = Instance a v

-- The same for a continuation, which is given the bits u.
rest : (m j : Nat) → Val (m + j) → Val j
rest zero    j ω       = ω
rest (suc m) j (ω , _) = rest m j ω

Leads : {j k : Nat} → Continue j k → Val j → Val k → Set
Leads {j} {k} (continue m β s) u v = Σ (Val (m + j)) λ θ → (rest m j θ ≡ u) × In (m + j) θ β × (read (m + j) k s θ ≡ v)

-- Never empty, and here is an instance.
occupied : {k : Nat} (a : Answer k) → Instance a (one a)
occupied (answer n σ r) = model n σ , model-in n σ , refl

------------------------------------------------------------------------
-- Forms in the place of unknowns: the value of what is put in

private
  not-not : (b : Bool) → not (not b) ≡ b
  not-not true  = refl
  not-not false = refl

  xor-not : (p b : Bool) → xor (not p) b ≡ not (xor p b)
  xor-not true  b = sym (not-not b)
  xor-not false b = refl

pair≡ : {A B : Set} {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → (a , b) ≡ (a′ , b′)
pair≡ refl refl = refl

negated-val : (n : Nat) (ω : Val n) (p : Bool) (f : Form n) → val n ω (negated p f) ≡ xor p (val n ω f)
negated-val n ω p     (q , nothing) = refl
negated-val n ω true  (q , just x)  = xor-not q (look n ω x)
negated-val n ω false (q , just x)  = refl

at-val : {n : Nat} (k : Nat) (r : Row n k) (ω : Val n) (x : Var k) → val n ω (at r x) ≡ look k (read n k r ω) x
at-val (suc k) (r , f) ω (inl _) = refl
at-val (suc k) (r , f) ω (inr x) = at-val k r ω x

put-val : {n k : Nat} (r : Row n k) (ω : Val n) (f : Form k) → val n ω (put r f) ≡ val k (read n k r ω) f
put-val         r ω (p , nothing) = refl
put-val {n} {k} r ω (p , just x)  = trans (negated-val n ω p (at r x)) (cong (xor p) (at-val k r ω x))

put-all-read : {n j : Nat} (k : Nat) (r : Row n j) (s : Row j k) (ω : Val n) → read n k (put-all k r s) ω ≡ read j k s (read n j r ω)
put-all-read zero    r s       ω = refl
put-all-read (suc k) r (s , f) ω = pair≡ (put-all-read k r s ω) (put-val r ω f)

older-val : {n : Nat} (ω : Val n) (b : Bool) (f : Form n) → val (suc n) (ω , b) (older f) ≡ val n ω f
older-val ω b (p , nothing) = refl
older-val ω b (p , just x)  = refl

older-read : {n : Nat} (k : Nat) (r : Row n k) (ω : Val n) (b : Bool) → read (suc n) k (older-all k r) (ω , b) ≡ read n k r ω
older-read zero    r       ω b = refl
older-read (suc k) (r , f) ω b = pair≡ (older-read k r ω b) (older-val ω b f)

-- Fresh unknowns keep their bits, and the given ones are read from what is below.
under-read : (m : Nat) {n j : Nat} (r : Row n j) (ω : Val (m + n)) (b : Bool)
           → read (suc m + n) (suc m + j) (under (suc m) r) (ω , b) ≡ (read (m + n) (m + j) (under m r) ω , b)
under-read m {j = j} r ω b = pair≡ (older-read (m + j) (under m r) ω b) refl

under-rest : (m : Nat) {n j : Nat} (r : Row n j) (ω : Val (m + n)) → rest m j (read (m + n) (m + j) (under m r) ω) ≡ read n j r (rest m n ω)
under-rest zero    r ω       = refl
under-rest (suc m) {j = j} r (ω , b) = trans (cong (rest m j) (older-read (m + j) (under m r) ω b)) (under-rest m r ω)

------------------------------------------------------------------------
-- Narrowing

private
  swap-ends : {a a′ b b′ : Bool} → a ≡ a′ → b ≡ b′ → (a ≡ b) ⇔ (a′ ≡ b′)
  swap-ends p q = (λ e → trans (sym p) (trans e q)) , λ e → trans p (trans e (sym q))

  _then_ : {P Q R : Set} → P ⇔ Q → Q ⇔ R → P ⇔ R
  (f , g) then (h , i) = (λ p → h (f p)) , λ r → g (i r)

-- What is told to the store says exactly what the caller said about the visible bits.
told : {n k : Nat} (r : Row n k) (c : Atom k) (ω : Val n)
     → (val n ω (put r (fst (sides c))) ≡ val n ω (put r (snd (sides c)))) ⇔ Sat k (read n k r ω) c
told {n} {k} r c ω = swap-ends (put-val r ω (fst (sides c))) (put-val r ω (snd (sides c))) then sides-mean k (read n k r ω) c

store-refined : {n k : Nat} (σ : Store n) (r : Row n k) (c : Atom k)
              → Exact n (meet n σ (put r (fst (sides c))) (put r (snd (sides c)))) (λ ω → In n ω σ × Sat k (read n k r ω) c)
store-refined {n} σ r c = exact-⇔ n (meet n σ (put r (fst (sides c))) (put r (snd (sides c))))
  (λ ω → (λ { (i , e) → i , fst (told r c ω) e }) , λ { (i , s) → i , snd (told r c ω) s })
  (meet-exact n σ (put r (fst (sides c))) (put r (snd (sides c))))

private
  row-exact : {n k : Nat} (r : Row n k) (t : Maybe (Store n)) {P : Val n → Set} → Exact n t P → (v : Val k)
            → Instance? (with-row n r t) v ⇔ Σ (Val n) λ ω → P ω × (read n k r ω ≡ v)
  row-exact r nothing  e v = (λ ()) , λ { (ω , p , _) → e ω p }
  row-exact r (just τ) e v = (λ { (ω , i , q) → ω , fst (e ω) i , q }) , λ { (ω , p , q) → ω , snd (e ω) p , q }

refined : {k : Nat} (c : Atom k) (a : Answer k) (v : Val k) → Instance? (refine c a) v ⇔ (Instance a v × Sat k v c)
refined {k} c (answer n σ r) v = let f , g = row-exact r _ (store-refined σ r c) v in
  (λ i → let ω , (m , s) , e = f i in (ω , m , e) , subst (λ v → Sat k v c) e s) ,
  λ { ((ω , m , e) , s) → g (ω , (m , subst (λ v → Sat k v c) (sym e) s) , e) }

-- Refused exactly if no instance satisfies the constraint.
refused : {k : Nat} (c : Atom k) (a : Answer k) → (refine c a ≡ nothing) ⇔ ((v : Val k) → Instance a v → Sat k v c → ⊥)
refused {k} c a = (λ e v i s → subst (λ t → Instance? t v) e (snd (refined c a v) (i , s))) , λ h → none (refine c a) (λ v i → let j , s = fst (refined c a v) i in h v j s)
  where
  none : (t : Maybe (Answer k)) → ((v : Val k) → Instance? t v → ⊥) → t ≡ nothing
  none nothing  h = refl
  none (just b) h = ⊥-elim (h (one b) (occupied b))

-- Certain is what holds in every instance.
private
  differ : (a b : Bool) → (a ≡ b → ⊥) → a ≡ not b
  differ true  true  h = ⊥-elim (h refl)
  differ true  false h = refl
  differ false true  h = refl
  differ false false h = ⊥-elim (h refl)

  same-or : (a b : Bool) → ((a ≡ b → ⊥) → ⊥) → a ≡ b
  same-or true  true  h = refl
  same-or true  false h = ⊥-elim (h λ ())
  same-or false true  h = ⊥-elim (h λ ())
  same-or false false h = refl

  apart : (a b : Bool) → a ≡ b → a ≡ not b → ⊥
  apart true  true  p ()
  apart true  false () q
  apart false true  () q
  apart false false p ()

opposed : {k : Nat} (v : Val k) (c : Atom k) → (Sat k v (opposite c) → ⊥) ⇔ Sat k v c
opposed {k} v (x is b) = (λ h → same-or (look k v x) b (λ d → h (differ _ b d))) , λ p q → apart (look k v x) b p q
opposed {k} v (x ≐ y)  = (λ h → same-or (look k v x) (look k v y) h) , λ p d → d p
opposed {k} v (x ≢ y)  = (λ h → h) , λ h → h

certain : {k : Nat} (c : Atom k) (a : Answer k) → (sure c a ≡ true) ⇔ ((v : Val k) → Instance a v → Sat k v c)
certain {k} c a = (λ e v i → fst (opposed v c) (fst (refused (opposite c) a) (empty (refine (opposite c) a) e) v i)) ,
  λ h → cong is-nothing (snd (refused (opposite c) a) λ v i s → snd (opposed v c) (h v i) s)
  where
  empty : {A : Set} (t : Maybe A) → is-nothing t ≡ true → t ≡ nothing
  empty nothing  e = refl
  empty (just x) ()

------------------------------------------------------------------------
-- A budget. A stopped run gives back the answer so far and all it still owes.

Says : {k : Nat} → Narrowed k → Val k → Set
Says (done a)       v = Instance a v
Says impossible     v = ⊥
Says {k} (owing a c cs) v = Instance a v × All k v (c ∷ cs)

narrowed : {k : Nat} (q : Nat) (cs : Problem k) (a : Answer k) (v : Val k) → Says (narrow q cs a) v ⇔ (Instance a v × All k v cs)
narrowed q       []       a v = (λ i → i , tt) , fst
narrowed zero    (c ∷ cs) a v = (λ x → x) , λ x → x
narrowed {k} (suc q) (c ∷ cs) a v = by (refine c a) (refined c a v)
  where
  by : (t : Maybe (Answer k)) → Instance? t v ⇔ (Instance a v × Sat k v c) → Says (narrow-rest q cs t) v ⇔ (Instance a v × (Sat k v c × All k v cs))
  by nothing  (f , g) = (λ ()) , λ { (i , s , _) → g (i , s) }
  by (just b) (f , g) = let f′ , g′ = narrowed q cs b v in
    (λ x → let i , l = f′ x ; j , s = f i in j , s , l) , λ { (i , s , l) → g′ (g (i , s) , l) }

-- Stopping is no loss: going on is the same as a larger budget at once.
resumed : {k : Nat} (p q : Nat) (cs : Problem k) (a : Answer k) → resume q (narrow p cs a) ≡ narrow (p + q) cs a
resumed zero    zero    []       a = refl
resumed zero    (suc q) []       a = refl
resumed (suc p) q       []       a = refl
resumed zero    q       (c ∷ cs) a = refl
resumed {k} (suc p) q (c ∷ cs) a = by (refine c a)
  where
  by : (t : Maybe (Answer k)) → resume q (narrow-rest p cs t) ≡ narrow-rest (p + q) cs t
  by nothing  = refl
  by (just b) = resumed p q cs b

------------------------------------------------------------------------
-- Going on

private
  pour-rest-exact : {n j : Nat} (r : Row n j) (d : Maybe (Form j)) (f : Form n) (t : Maybe (Store n)) {P : Val n → Set} → Exact n t P
                  → Exact n (pour-rest (into r d) f t) (λ ω → P ω × Defined j (read n j r ω) (val n ω f) d)
  pour-rest-exact r nothing  f nothing  e ω (p , _) = e ω p
  pour-rest-exact r (just h) f nothing  e ω (p , _) = e ω p
  pour-rest-exact r nothing  f (just τ) e ω = (λ i → fst (e ω) i , tt) , λ { (p , _) → snd (e ω) p }
  pour-rest-exact {n} r (just h) f (just τ) e = exact-⇔ n (meet n τ f (put r h))
    (λ ω → (λ { (i , q) → fst (e ω) i , trans q (put-val r ω h) }) , λ { (p , q) → snd (e ω) p , trans q (sym (put-val r ω h)) })
    (meet-exact n τ f (put r h))

pour-exact : (j : Nat) {n : Nat} (β : Store j) (r : Row n j) (σ : Store n) → Exact n (pour j β r σ) (λ ω → In n ω σ × In j (read n j r ω) β)
pour-exact zero    β       r       σ ω = (λ i → i , tt) , fst
pour-exact (suc j) {n} (β , d) (r , f) σ = exact-⇔ n (pour-rest (into r d) f (pour j β r σ))
  (λ ω → (λ { ((i , p) , q) → i , p , q }) , λ { (i , p , q) → (i , p) , q })
  (pour-rest-exact r d f (pour j β r σ) (pour-exact j β r σ))

-- What a store says of the unknowns above the given ones.
Above : (m j : Nat) → Val (m + j) → Store (m + j) → Set
Above zero    j θ       β       = ⊤
Above (suc m) j (θ , b) (β , d) = Above m j θ β × Defined (m + j) θ b d

split : (m j : Nat) (θ : Val (m + j)) (β : Store (m + j)) → In (m + j) θ β ⇔ (In j (rest m j θ) (given-part m j β) × Above m j θ β)
split zero    j θ       β       = (λ i → i , tt) , fst
split (suc m) j (θ , b) (β , d) = let f , g = split m j θ β in
  (λ { (i , x) → let p , q = f i in p , q , x }) , λ { (p , q , x) → g (p , q) , x }

defined-into : {n j : Nat} (r : Row n j) (ω : Val n) (b : Bool) (d : Maybe (Form j)) → Defined n ω b (into r d) ⇔ Defined j (read n j r ω) b d
defined-into r ω b nothing  = (λ x → x) , λ x → x
defined-into r ω b (just h) = (λ q → trans q (put-val r ω h)) , λ q → trans q (sym (put-val r ω h))

grafted : (m : Nat) {n j : Nat} (β : Store (m + j)) (r : Row n j) (τ : Store n) (ω : Val (m + n))
        → In (m + n) ω (graft m β r τ) ⇔ (In n (rest m n ω) τ × Above m j (read (m + n) (m + j) (under m r) ω) β)
grafted zero    β       r τ ω       = (λ i → i , tt) , fst
grafted (suc m) {n} {j} (β , d) r τ (ω , b) = let f , g = grafted m β r τ ω ; f′ , g′ = defined-into (under m r) ω b d in
  (λ { (i , x) → let p , q = f i in p , subst (λ θ → Above (suc m) j θ (β , d)) (sym (under-read m r ω b)) (q , f′ x) }) ,
  λ { (p , q) → let q , x = subst (λ θ → Above (suc m) j θ (β , d)) (under-read m r ω b) q in g (p , q) , g′ x }

-- A valuation of the fresh unknowns over that of the old ones. The bits given are read
-- from the old ones, so both sides speak of the same bits.
lifted : (m : Nat) {n j : Nat} (r : Row n j) (ω : Val n) (θ : Val (m + j)) → rest m j θ ≡ read n j r ω
       → Σ (Val (m + n)) λ ψ → (rest m n ψ ≡ ω) × (read (m + n) (m + j) (under m r) ψ ≡ θ)
lifted zero    r ω θ       e = ω , refl , sym e
lifted (suc m) r ω (θ , b) e = let ψ , p , q = lifted m r ω θ e in (ψ , b) , p , trans (under-read m r ψ b) (pair≡ q refl)

-- The result has exactly the bits that some instance of the first answer leads to.
composed : {j k : Nat} (a : Answer j) (N : Continue j k) (v : Val k) → Instance? (andThen a N) v ⇔ Σ (Val j) λ u → Instance a u × Leads N u v
composed {j} {k} (answer n σ r) (continue m β s) v = by (pour j (given-part m j β) r σ) (pour-exact j (given-part m j β) r σ)
  where
  by : (t : Maybe (Store n)) → Exact n t (λ ω → In n ω σ × In j (read n j r ω) (given-part m j β))
     → Instance? (on-top n r (continue m β s) t) v ⇔ Σ (Val j) λ u → Instance (answer n σ r) u × Leads (continue m β s) u v
  by nothing  e = (λ ()) , λ { (u , (ω , i , p) , θ , q , b , _) →
    e ω (i , subst (λ u → In j u (given-part m j β)) (trans q (sym p)) (fst (fst (split m j θ β) b))) }
  by (just τ) e =
    (λ { (ψ , i , p) → let t , q = fst (grafted m β r τ ψ) i ; x , y = fst (e (rest m n ψ)) t ; θ = read (m + n) (m + j) (under m r) ψ in
      read n j r (rest m n ψ) , (rest m n ψ , x , refl) , θ , under-rest m r ψ ,
      snd (split m j θ β) (subst (λ u → In j u (given-part m j β)) (sym (under-rest m r ψ)) y , q) , trans (sym (put-all-read k (under m r) s ψ)) p }) ,
    λ { (u , (ω , i , p) , θ , q , b , w) → let ψ , e₁ , e₂ = lifted m r ω θ (trans q (sym p)) ; x , y = fst (split m j θ β) b in
      ψ , snd (grafted m β r τ ψ)
        ( subst (λ ω → In n ω τ) (sym e₁) (snd (e ω) (i , subst (λ u → In j u (given-part m j β)) (trans q (sym p)) x))
        , subst (λ θ → Above m j θ β) (sym e₂) y)
      , trans (put-all-read k (under m r) s ψ) (trans (cong (read (m + j) k s) e₂) w) }

------------------------------------------------------------------------
-- Computing with the visible bits, and dropping some of them

viewed : {j k : Nat} (s : Row j k) (a : Answer j) (v : Val k) → Instance (view s a) v ⇔ Σ (Val j) λ u → Instance a u × (read j k s u ≡ v)
viewed {k = k} s (answer n σ r) v =
  (λ { (ω , i , e) → read n _ r ω , (ω , i , refl) , trans (sym (put-all-read k r s ω)) e }) ,
  λ { (u , (ω , i , p) , e) → ω , i , trans (put-all-read k r s ω) (trans (cong (read _ k s) p) e) }

lower-val : {n : Nat} (ω : Val n) (h : Form n) (f : Form (suc n)) → val n ω (lower n h (top n f)) ≡ val (suc n) (ω , val n ω h) f
lower-val     ω h (p , nothing)      = refl
lower-val {n} ω h (p , just (inl _)) = negated-val n ω p h
lower-val     ω h (p , just (inr x)) = refl

replaced-read : {n : Nat} (k : Nat) (h : Form n) (r : Row (suc n) k) (ω : Val n) → read n k (replaced k h r) ω ≡ read (suc n) k r (ω , val n ω h)
replaced-read zero    h r       ω = refl
replaced-read (suc k) h (r , f) ω = pair≡ (replaced-read k h r ω) (lower-val ω h f)

-- If the newest unknown isn't mentioned, its bit doesn't matter.
Skips : {n : Nat} (k : Nat) → Row (suc n) k → Maybe (Row n k) → Set
Skips     k r nothing  = ⊤
Skips {n} k r (just s) = (ω : Val n) (b : Bool) → read (suc n) k r (ω , b) ≡ read n k s ω

without-read : {n : Nat} (k : Nat) (r : Row (suc n) k) → Skips k r (without k r)
without-read         zero    r       ω b = refl
without-read {n} (suc k) (r , f) = both (without k r) (without-read k r) (top n f) (same-top f)
  where
  Same : Form (suc n) → Bool ⊎ Form n → Set
  Same f (inl _) = ⊤
  Same f (inr g) = (ω : Val n) (b : Bool) → val (suc n) (ω , b) f ≡ val n ω g
  same-top : (f : Form (suc n)) → Same f (top n f)
  same-top (p , nothing)      ω b = refl
  same-top (p , just (inl _))     = tt
  same-top (p , just (inr x)) ω b = refl
  both : (t : Maybe (Row n k)) → Skips k r t → (g : Bool ⊎ Form n) → Same f g → Skips (suc k) (r , f) (together t g)
  both nothing  h g       q     = tt
  both (just s) h (inl _) q     = tt
  both (just s) h (inr g) q ω b = pair≡ (h ω b) (q ω b)

dropped : {k : Nat} (a : Answer k) (v : Val k) → Instance (drop a) v ⇔ Instance a v
dropped (answer zero σ r) v = (λ x → x) , λ x → x
dropped {k} (answer (suc n) (σ , just h) r) v =
  (λ { (ω , i , e) → (ω , val n ω h) , (i , refl) , trans (sym (replaced-read k h r ω)) e }) ,
  λ { ((ω , b) , (i , d) , e) → ω , i , trans (replaced-read k h r ω) (trans (cong (λ b → read (suc n) k r (ω , b)) (sym d)) e) }
dropped {k} (answer (suc n) (σ , nothing) r) v with without k r | without-read k r
... | nothing | _ = (λ x → x) , λ x → x
... | just s  | h = (λ { (ω , i , e) → (ω , false) , (i , tt) , trans (h ω false) e }) , λ { ((ω , b) , (i , _) , e) → ω , i , trans (sym (h ω b)) e }
