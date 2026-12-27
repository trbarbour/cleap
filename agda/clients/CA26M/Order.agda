{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA26M, which draws come first in a value, read off the source term. For each expression
-- three things are worked out: whose keys it can hold, whether nothing but choices stands
-- before its numbers, and whether all the draws of one given variable come before all others.
-- The last holds for a recursion ON that variable, if its other parts read no key of the outside.
-- It reads the source term and what the caller says of the variables. The theorem is for
-- every program that translates the term.
module CA26M.Order where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime
open import Kics.Supplies using (_occurs-in_)
open import Kics.Types
open import Meaning.Demand hiding (join)
open import Link.Read
open import Link.Translate
open import CA21N.Origin

------------------------------------------------------------------------
-- The source side

-- The keys that a value can hold: none, some of a region that is fixed, or any
data Whose : Set where
  none own any : Whose

infixr 5 _∨_
_∨_ : Whose → Whose → Whose
none ∨ w    = w
own  ∨ none = own
own  ∨ w    = w
any  ∨ w    = any

-- Said of a value. `leader` is a variable of the context `W`, all of whose draws come first.
record Shape (W : Ctx) : Set where
  constructor shape
  field
    whose  : Whose
    flat   : Bool
    leader : Maybe (Var W nat)
open Shape

Shapes : Ctx → Ctx → Set
Shapes W ∅       = ⊤
Shapes W (Γ ▸ τ) = Shapes W Γ × Shape W


infixr 6 _and_
_and_ : Bool → Bool → Bool
true  and b = b
false and b = false

by-loud : Bool → Whose
by-loud true  = own
by-loud false = none

no-keys : Whose → Bool
no-keys none = true
no-keys _    = false

only-own : {X : Set} → Whose → Maybe X → Maybe X
only-own any m = nothing
only-own _   m = m

module _ {W : Ctx} where

  gathered : (Γ : Ctx) → Flags Γ → Shapes W Γ → Whose
  gathered ∅       fs           ss       = none
  gathered (Γ ▸ τ) (fs , true)  (ss , s) = gathered Γ fs ss ∨ whose s
  gathered (Γ ▸ τ) (fs , false) (ss , s) = gathered Γ fs ss

  looked : ∀ {Γ τ} → Var Γ τ → Shapes W Γ → Shape W
  looked here      (ss , s) = s
  looked (there x) (ss , s) = looked x ss

  whose-of : ∀ {Γ τ} → Exp Γ τ → Shapes W Γ → Whose
  whose-of {Γ} e ss = by-loud (loud e) ∨ gathered Γ (uses e) ss

  -- Of a recursion, without the number that it runs on
  rest-of : ∀ {Γ τ} → Exp Γ τ → Exp (Γ ▸ nat ▸ τ) τ → Shapes W Γ → Whose
  rest-of {Γ} z b ss = by-loud (loud z or loud b) ∨ gathered Γ (both-flags Γ (uses z) (fst (fst (uses b)))) ss

  still : Shape W
  still = shape none true nothing

  flat-of   : ∀ {Γ τ} → Exp Γ τ → Shapes W Γ → Bool
  leader-of : ∀ {Γ τ} → Exp Γ τ → Shapes W Γ → Maybe (Var W nat)
  shapes-of : ∀ {Γ Φ} → Args Γ Φ → Shapes W Γ → Shapes W Φ
  flat-of (var x)     ss = flat (looked x ss)
  flat-of zeroᵉ       ss = true
  flat-of (sucᵉ e)    ss = no-keys (whose-of e ss)
  flat-of (pairᵉ a b) ss = false
  flat-of (a ⁇ᵉ b)    ss = flat-of a ss and flat-of b ss
  flat-of failᵉ       ss = true
  flat-of (bindᵉ a b) ss = flat-of b (ss , shape (whose-of a ss) (flat-of a ss) (leader-of a ss))
  flat-of (call c as) ss = flat-of c (shapes-of as ss)
  flat-of (rec e z b) ss = flat-of e ss and (flat-of z ss and flat-of b ((ss , still) , shape (rest-of z b ss) true nothing))
  leader-of (var x)     ss = leader (looked x ss)
  leader-of zeroᵉ       ss = nothing
  leader-of (sucᵉ e)    ss = nothing
  leader-of (pairᵉ a b) ss = nothing
  leader-of (a ⁇ᵉ b)    ss = nothing
  leader-of failᵉ       ss = nothing
  leader-of (bindᵉ a b) ss = leader-of b (ss , shape (whose-of a ss) (flat-of a ss) (leader-of a ss))
  leader-of (call c as) ss = leader-of c (shapes-of as ss)
  leader-of (rec e z b) ss = only-own (rest-of z b ss) (leader-of e ss)
  shapes-of ε        ss = tt
  shapes-of (as ▹ a) ss = shapes-of as ss , shape (whose-of a ss) (flat-of a ss) (leader-of a ss)

  shape-of : ∀ {Γ τ} → Exp Γ τ → Shapes W Γ → Shape W
  shape-of e ss = shape (whose-of e ss) (flat-of e ss) (leader-of e ss)

------------------------------------------------------------------------
-- What is said of values

-- Only choices and failures stand before the numbers, and no number holds a key.
Flat : Natᴸ → Set
Flat zeroᴸ           = ⊤
Flat (sucᴸ t)        = (i : ID) → insideᴺ i t → ⊥
Flat (choiceᴺ i l r) = Flat l × Flat r
Flat failᴺ           = ⊤

-- Those choices, without the numbers
tops : Natᴸ → Tree ⊤
tops zeroᴸ           = ret tt
tops (sucᴸ t)        = ret tt
tops (choiceᴺ i l r) = choice i (tops l) (tops r)
tops failᴺ           = fail

-- `t` begins with the choices of `s`. Every key below them is in `Q`.
data Led (Q : ID → Set) : Tree ⊤ → Natᴸ → Set where
  then   : {t : Natᴸ} → ((i : ID) → insideᴺ i t → Q i) → Led Q (ret tt) t
  first  : {i : ID} {s s′ : Tree ⊤} {l r : Natᴸ} → Led Q s l → Led Q s′ r → Led Q (choice i s s′) (choiceᴺ i l r)
  failed : Led Q fail failᴺ

no-key-flat : (t : Natᴸ) → ((i : ID) → insideᴺ i t → ⊥) → Flat t
no-key-flat zeroᴸ           no = tt
no-key-flat (sucᴸ t)        no = no
no-key-flat (choiceᴺ i l r) no = ⊥-elim (no i (inl refl))
no-key-flat failᴺ           no = tt

-- A flat value begins with its own choices.
flat-led : (Q : ID → Set) (t : Natᴸ) → Flat t → Led Q (tops t) t
flat-led Q zeroᴸ           f       = then λ i ()
flat-led Q (sucᴸ t)        f       = then λ i o → ⊥-elim (f i o)
flat-led Q (choiceᴺ i l r) (f , g) = first (flat-led Q l f) (flat-led Q r g)
flat-led Q failᴺ           f       = failed

FlatAt : (τ : Ty) → Lifted τ → Set
FlatAt nat           t = Flat t
FlatAt (nat ⊗ nat)   t = ⊤
FlatAt (nat ⊗ (_ ⊗ _)) t = ⊤
FlatAt ((_ ⊗ _) ⊗ _)   t = ⊤

LedAt : (ID → Set) → (τ : Ty) → Tree ⊤ → Lifted τ → Set
LedAt Q nat             s t = Led Q s t
LedAt Q (nat ⊗ nat)     s t = ⊤
LedAt Q (nat ⊗ (_ ⊗ _)) s t = ⊤
LedAt Q ((_ ⊗ _) ⊗ _)   s t = ⊤

private
  flat-choice : (τ : Ty) (i : ID) (l r : Lifted τ) → FlatAt τ l → FlatAt τ r → FlatAt τ (choiceOf τ i l r)
  flat-choice nat             i l r p q = p , q
  flat-choice (nat ⊗ nat)     i l r p q = tt
  flat-choice (nat ⊗ (_ ⊗ _)) i ()
  flat-choice ((_ ⊗ _) ⊗ _)   i ()

  flat-fails : (τ : Ty) (t : Lifted τ) → Fails τ t → FlatAt τ t
  flat-fails nat         t refl = tt
  flat-fails (nat ⊗ nat) t e    = tt
  flat-fails (nat ⊗ (_ ⊗ _)) ()
  flat-fails ((_ ⊗ _) ⊗ _)   ()

  led-then : (Q : ID → Set) (τ : Ty) (t : Lifted τ) → ((i : ID) → Inside τ i t → Q i) → LedAt Q τ (ret tt) t
  led-then Q nat             t k = then k
  led-then Q (nat ⊗ nat)     t k = tt
  led-then Q (nat ⊗ (_ ⊗ _)) ()
  led-then Q ((_ ⊗ _) ⊗ _)   ()

  led-choice : (Q : ID → Set) (τ : Ty) (i : ID) {s s′ : Tree ⊤} (l r : Lifted τ) → LedAt Q τ s l → LedAt Q τ s′ r → LedAt Q τ (choice i s s′) (choiceOf τ i l r)
  led-choice Q nat             i l r p q = first p q
  led-choice Q (nat ⊗ nat)     i l r p q = tt
  led-choice Q (nat ⊗ (_ ⊗ _)) i ()
  led-choice Q ((_ ⊗ _) ⊗ _)   i ()

  led-fails : (Q : ID → Set) (τ : Ty) (t : Lifted τ) → Fails τ t → LedAt Q τ fail t
  led-fails Q nat         t refl = failed
  led-fails Q (nat ⊗ nat) t e    = tt
  led-fails Q (nat ⊗ (_ ⊗ _)) ()
  led-fails Q ((_ ⊗ _) ⊗ _)   ()

  fails-empty : (τ : Ty) (t : Lifted τ) {i : ID} → Fails τ t → Inside τ i t → ⊥
  fails-empty nat         t refl ()
  fails-empty (nat ⊗ nat) t refl ()
  fails-empty (nat ⊗ (_ ⊗ _)) ()
  fails-empty ((_ ⊗ _) ⊗ _)   ()

  of-choice : (τ : Ty) (j : ID) (l r : Lifted τ) {i : ID} → Inside τ i (choiceOf τ j l r) → (i ≡ j) ⊎ (Inside τ i l ⊎ Inside τ i r)
  of-choice nat         j l r o = o
  of-choice (nat ⊗ nat) j l r o = o
  of-choice (nat ⊗ (_ ⊗ _)) j ()
  of-choice ((_ ⊗ _) ⊗ _)   j ()

  left-of : (Δ : Ctx) (fs hs : Flags Δ) (δ : Envᴸ Δ) {i : ID} → Used Δ fs δ i → Used Δ (both-flags Δ fs hs) δ i
  left-of (Δ ▸ σ) (fs , b) (hs , c) (δ , t) (inl u)       = inl (left-of Δ fs hs δ u)
  left-of (Δ ▸ σ) (fs , b) (hs , c) (δ , t) (inr (e , o)) = inr (or-left b c e , o)

  right-of : (Δ : Ctx) (fs hs : Flags Δ) (δ : Envᴸ Δ) {i : ID} → Used Δ hs δ i → Used Δ (both-flags Δ fs hs) δ i
  right-of (Δ ▸ σ) (fs , b) (hs , c) (δ , t) (inl u)       = inl (right-of Δ fs hs δ u)
  right-of (Δ ▸ σ) (fs , b) (hs , c) (δ , t) (inr (e , o)) = inr (or-right b c e , o)

  each-true : (b c : Bool) → (b and c) ≡ true → (b ≡ true) × (c ≡ true)
  each-true true  c e = refl , e
  each-true false c ()

------------------------------------------------------------------------
-- The theorem. `ω` holds the values of the variables that may lead, and `Q` is any set of keys that
-- has every region of the program in it.

module Means {W : Ctx} (ω : Envᴸ W) (Q : ID → Set) where

  In : Whose → ID → Set
  In none i = ⊥
  In own  i = Q i
  In any  i = ⊤

  LedBy : (τ : Ty) → Maybe (Var W nat) → Lifted τ → Set
  LedBy τ nothing  t = ⊤
  LedBy τ (just x) t = LedAt Q τ (tops (valueᴸ x ω)) t × Flat (valueᴸ x ω)

  record Good (τ : Ty) (s : Shape W) (t : Lifted τ) : Set where
    constructor good
    field
      keys-in : (i : ID) → Inside τ i t → In (whose s) i
      is-flat : flat s ≡ true → FlatAt τ t
      is-led  : LedBy τ (leader s) t
  open Good

  Goods : (Γ : Ctx) → Shapes W Γ → Envᴸ Γ → Set
  Goods ∅       ss       γ       = ⊤
  Goods (Γ ▸ τ) (ss , s) (γ , t) = Goods Γ ss γ × Good τ s t

  private
    in-left : (v w : Whose) {i : ID} → In v i → In (v ∨ w) i
    in-left own none o = o
    in-left own own  o = o
    in-left own any  o = tt
    in-left any w    o = tt

    in-right : (v w : Whose) {i : ID} → In w i → In (v ∨ w) i
    in-right none w    o = o
    in-right own  own  o = o
    in-right own  any  o = tt
    in-right any  w    o = tt

    of-used : (Γ : Ctx) (fs : Flags Γ) (ss : Shapes W Γ) (γ : Envᴸ Γ) {i : ID} → Goods Γ ss γ → Used Γ fs γ i → In (gathered Γ fs ss) i
    of-used (Γ ▸ τ) (fs , true)  (ss , s) (γ , t) (gs , g) (inl u)        = in-left (gathered Γ fs ss) (whose s) (of-used Γ fs ss γ gs u)
    of-used (Γ ▸ τ) (fs , true)  (ss , s) (γ , t) (gs , g) (inr (_ , o))  = in-right (gathered Γ fs ss) (whose s) (keys-in g _ o)
    of-used (Γ ▸ τ) (fs , false) (ss , s) (γ , t) (gs , g) (inl u)        = of-used Γ fs ss γ gs u
    of-used (Γ ▸ τ) (fs , false) (ss , s) (γ , t) (gs , g) (inr (() , _))

    of-loud : (l : Bool) {i : ID} → l ≡ true → Q i → In (by-loud l) i
    of-loud true  _  q = q
    of-loud false () q

    good-of : ∀ {Γ τ} (x : Var Γ τ) (ss : Shapes W Γ) (γ : Envᴸ Γ) → Goods Γ ss γ → Good τ (looked x ss) (valueᴸ x γ)
    good-of here      (ss , s) (γ , t) (gs , g) = g
    good-of (there x) (ss , s) (γ , t) (gs , g) = good-of x ss γ gs

    keyless : (w : Whose) → no-keys w ≡ true → {i : ID} → In w i → ⊥
    keyless none e o = o
    keyless own  () o
    keyless any  () o

    -- At most the keys of the region
    Small : Whose → Set
    Small none = ⊤
    Small own  = ⊤
    Small any  = ⊥

    own-in : (w : Whose) → Small w → {i : ID} → In w i → Q i
    own-in none k ()
    own-in own  k q = q
    own-in any  () q

    -- A leader is only named if the rest is small.
    by-small : (w : Whose) (m : Maybe (Var W nat)) (τ : Ty) (t : Lifted τ) → (Small w → LedBy τ m t) → LedBy τ (only-own w m) t
    by-small none m τ t l = l tt
    by-small own  m τ t l = l tt
    by-small any  m τ t l = tt

  Inner : Region → Set
  Inner A = (i : ID) → A ∋ i → Q i

  keys-right : ∀ {Γ τ e f A} → Tr Γ τ e f A → Inner A → (ss : Shapes W Γ) (γ : Envᴸ Γ) → Goods Γ ss γ → (i : ID) → Inside τ i (f γ) → In (whose-of e ss) i
  keys-right {Γ} {e = e} t q ss γ gs i o = go (origin t γ i o)
    where
    go : Origin (loud e) _ Γ (uses e) γ i → _
    go (inl (l , a)) = in-left (by-loud (loud e)) _ (of-loud (loud e) l (q i a))
    go (inr u)       = in-right (by-loud (loud e)) _ (of-used Γ (uses e) ss γ gs u)

  means  : ∀ {Γ τ e f A} → Tr Γ τ e f A → Inner A → (ss : Shapes W Γ) (γ : Envᴸ Γ) → Goods Γ ss γ → Good τ (shape-of e ss) (f γ)
  flats  : ∀ {Γ τ e f A} → Tr Γ τ e f A → Inner A → (ss : Shapes W Γ) (γ : Envᴸ Γ) → Goods Γ ss γ → flat-of e ss ≡ true → FlatAt τ (f γ)
  leads  : ∀ {Γ τ e f A} → Tr Γ τ e f A → Inner A → (ss : Shapes W Γ) (γ : Envᴸ Γ) → Goods Γ ss γ → LedBy τ (leader-of e ss) (f γ)
  means* : ∀ {Γ Φ as gs A} → Tr* Γ Φ as gs A → Inner A → (ss : Shapes W Γ) (γ : Envᴸ Γ) → Goods Γ ss γ → Goods Φ (shapes-of as ss) (gs γ)
  means t q ss γ gs = good (keys-right t q ss γ gs) (flats t q ss γ gs) (leads t q ss γ gs)

  -- A recursion: `below-it` tells where its keys come from, for any number that it runs on.
  module Recursion {Γ : Ctx} {τ : Ty} {z : Exp Γ τ} {b : Exp (Γ ▸ nat ▸ τ) τ} {F : Supply → Natᴸ → Envᴸ Γ → Lifted τ} {fz : Supply → Envᴸ Γ → Lifted τ}
    {fb : Supply → Envᴸ (Γ ▸ nat ▸ τ) → Lifted τ} {zeros steps all : Supply → Region} {next : Supply → Supply}
    (unfolds : Unfolds F next fz fb) (tz : (s : Supply) → Tr Γ τ z (fz s) (zeros s)) (tb : (s : Supply) → Tr (Γ ▸ nat ▸ τ) τ b (fb s) (steps s))
    (rs : Steps next zeros steps all) (ss : Shapes W Γ) (γ : Envᴸ Γ) (gs : Goods Γ ss γ) where
    open Unfolds unfolds
    open Steps rs

    outer : Flags Γ
    outer = both-flags Γ (uses z) (fst (fst (uses b)))

    from-used : {i : ID} → Used Γ outer γ i → In (rest-of z b ss) i
    from-used u = in-right (by-loud (loud z or loud b)) _ (of-used Γ outer ss γ gs u)

    keys-of : (s : Supply) → Inner (all s) → (n : Natᴸ) (i : ID) → Inside τ i (F s n γ) → In (rest-of z b ss) i ⊎ insideᴺ i n
    keys-of s q zeroᴸ i o = go (origin (tz s) γ i (subst (Inside τ i) (at-zero s γ) o))
      where
      go : Origin (loud z) (zeros s) Γ (uses z) γ i → _
      go (inl (l , a)) = inl (in-left (by-loud (loud z or loud b)) _ (of-loud (loud z or loud b) (or-left (loud z) (loud b) l) (q i (zero-in s i a))))
      go (inr u)       = inl (from-used (left-of Γ (uses z) (fst (fst (uses b))) γ u))
    keys-of s q (sucᴸ n) i o = go (origin (tb s) ((γ , n) , F (next s) n γ) i (subst (Inside τ i) (at-suc s n γ) o))
      where
      go : Origin (loud b) (steps s) (Γ ▸ nat ▸ τ) (uses b) ((γ , n) , F (next s) n γ) i → In (rest-of z b ss) i ⊎ insideᴺ i n
      go (inl (l , a))             = inl (in-left (by-loud (loud z or loud b)) _ (of-loud (loud z or loud b) (or-right (loud z) (loud b) l) (q i (step-in s i a))))
      go (inr (inl (inl u)))       = inl (from-used (right-of Γ (uses z) (fst (fst (uses b))) γ u))
      go (inr (inl (inr (_ , p)))) = inr p
      go (inr (inr (_ , p)))       = keys-of (next s) (λ i a → q i (next-in s i a)) n i p
    keys-of s q (choiceᴺ j l r) i o = go (of-choice τ j (F s l γ) (F s r γ) (subst (Inside τ i) (at-choice s j l r γ) o))
      where
      wider : {n : Natᴸ} → (insideᴺ i n → insideᴺ i (choiceᴺ j l r)) → In (rest-of z b ss) i ⊎ insideᴺ i n → In (rest-of z b ss) i ⊎ insideᴺ i (choiceᴺ j l r)
      wider f (inl x) = inl x
      wider f (inr p) = inr (f p)
      go : (i ≡ j) ⊎ _ → In (rest-of z b ss) i ⊎ insideᴺ i (choiceᴺ j l r)
      go (inl e)       = inr (inl e)
      go (inr (inl p)) = wider {l} (λ x → inr (inl x)) (keys-of s q l i p)
      go (inr (inr p)) = wider {r} (λ x → inr (inr x)) (keys-of s q r i p)
    keys-of s q failᴺ i o = ⊥-elim (fails-empty τ (F s failᴺ γ) (at-fail s γ) o)

    -- Run on a number whose other keys are in `Q`, it holds none but such.
    leads-on : Small (rest-of z b ss) → (s : Supply) → Inner (all s) → {top : Tree ⊤} (n : Natᴸ) → Led Q top n → LedAt Q τ top (F s n γ)
    leads-on k s q n (then ks) = led-then Q τ (F s n γ) λ i o → go i (keys-of s q n i o)
      where
      go : (i : ID) → In (rest-of z b ss) i ⊎ insideᴺ i n → Q i
      go i (inl x) = own-in (rest-of z b ss) k x
      go i (inr p) = ks i p
    leads-on k s q _ (first {i} {l = l} {r} p p′) = subst (LedAt Q τ _) (sym (at-choice s i l r γ)) (led-choice Q τ i (F s l γ) (F s r γ) (leads-on k s q l p) (leads-on k s q r p′))
    leads-on k s q _ failed = led-fails Q τ (F s failᴺ γ) (at-fail s γ)

  flats (varᵗ {τ = τ} x eq) q ss γ gs e = subst (FlatAt τ) (sym (eq γ)) (is-flat (good-of x ss γ gs) e)
  flats (zeroᵗ eq) q ss γ gs e = subst Flat (sym (eq γ)) tt
  flats (sucᵗ {e = a} eq t) q ss γ gs e = subst Flat (sym (eq γ)) λ i o → keyless (whose-of a ss) e (keys-right t q ss γ gs i o)
  flats (failᵗ {τ = τ} {f = f} eq) q ss γ gs e = flat-fails τ (f γ) (eq γ)
  flats (pairᵗ eq t u _) q ss γ gs ()
  flats (choiceᵗ {τ = τ} {a} {b} {g = g} {h} i eq t u _ _) q ss γ gs e = subst (FlatAt τ) (sym (eq γ))
    (flat-choice τ i (g γ) (h γ) (flats t (λ i x → q i (inr (inl x))) ss γ gs (fst two)) (flats u (λ i x → q i (inr (inr x))) ss γ gs (snd two)))
    where two = each-true (flat-of a ss) (flat-of b ss) e
  flats (bindᵗ {τ = τ} {g = g} eq t u _) q ss γ gs e = subst (FlatAt τ) (sym (eq γ))
    (flats u (λ i x → q i (inr x)) _ (γ , g γ) (gs , means t (λ i x → q i (inl x)) ss γ gs) e)
  flats (callᵗ {τ = τ} {gs = hs} eq ts t _) q ss γ gs e = subst (FlatAt τ) (sym (eq γ)) (flats t (λ i x → q i (inr x)) _ (hs γ) (means* ts (λ i x → q i (inl x)) ss γ gs) e)
  flats {Γ} (recᵗ {τ = τ} {e = a} {z} {b} {g = g} {F = F} {all = all} next s eq unfolds t tz tb rs _) q ss γ gs e = subst (FlatAt τ) (sym (eq γ))
    (go s (λ i x → q i (inr x)) (g γ) (flats t (λ i x → q i (inl x)) ss γ gs (fst two)))
    where
    two = each-true (flat-of a ss) _ e
    three = each-true (flat-of z ss) _ (snd two)
    open Recursion unfolds tz tb rs ss γ gs
    open Unfolds unfolds
    open Steps rs
    go : (s : Supply) → Inner (all s) → (n : Natᴸ) → Flat n → FlatAt τ (F s n γ)
    go s q zeroᴸ    f = subst (FlatAt τ) (sym (at-zero s γ)) (flats (tz s) (λ i x → q i (zero-in s i x)) ss γ gs (fst three))
    go s q (sucᴸ n) f = subst (FlatAt τ) (sym (at-suc s n γ)) (flats (tb s) (λ i x → q i (step-in s i x)) _ ((γ , n) , F (next s) n γ)
      ((gs , good f (λ _ → no-key-flat n f) tt) , good (λ i o → without i (keys-of (next s) q′ n i o)) (λ _ → go (next s) q′ n (no-key-flat n f)) tt) (snd three))
      where
      q′ : Inner (all (next s))
      q′ i x = q i (next-in s i x)
      without : (i : ID) → In (rest-of z b ss) i ⊎ insideᴺ i n → In (rest-of z b ss) i
      without i (inl x) = x
      without i (inr p) = ⊥-elim (f i p)
    go s q (choiceᴺ i l r) (f , f′) = subst (FlatAt τ) (sym (at-choice s i l r γ)) (flat-choice τ i (F s l γ) (F s r γ) (go s q l f) (go s q r f′))
    go s q failᴺ f = flat-fails τ (F s failᴺ γ) (at-fail s γ)
  flats (inᵗ g t) q ss γ gs e = flats t (λ i x → q i (g i x)) ss γ gs e

  leads (varᵗ {τ = τ} x eq) q ss γ gs = subst (LedBy τ (leader (looked x ss))) (sym (eq γ)) (is-led (good-of x ss γ gs))
  leads (zeroᵗ eq) q ss γ gs = tt
  leads (sucᵗ eq t) q ss γ gs = tt
  leads (failᵗ eq) q ss γ gs = tt
  leads (pairᵗ eq t u _) q ss γ gs = tt
  leads (choiceᵗ i eq t u _ _) q ss γ gs = tt
  leads (bindᵗ {τ = τ} {a = a} {b} {g = g} eq t u _) q ss γ gs = subst (LedBy τ (leader-of b (ss , shape-of a ss))) (sym (eq γ))
    (leads u (λ i x → q i (inr x)) _ (γ , g γ) (gs , means t (λ i x → q i (inl x)) ss γ gs))
  leads (callᵗ {τ = τ} {c = c} {as} {gs = hs} eq ts t _) q ss γ gs = subst (LedBy τ (leader-of c (shapes-of as ss))) (sym (eq γ)) (leads t (λ i x → q i (inr x)) _ (hs γ) (means* ts (λ i x → q i (inl x)) ss γ gs))
  leads (recᵗ {τ = τ} {e = a} {z} {b} {g = g} {F = F} next s eq unfolds t tz tb rs _) q ss γ gs = subst (LedBy τ (leader-of (rec a z b) ss)) (sym (eq γ))
    (by-small (rest-of z b ss) (leader-of a ss) τ (F s (g γ) γ) λ k → by k (leader-of a ss) (leads t (λ i x → q i (inl x)) ss γ gs))
    where
    open Recursion unfolds tz tb rs ss γ gs
    by : Small (rest-of z b ss) → (m : Maybe (Var W nat)) → LedBy nat m (g γ) → LedBy τ m (F s (g γ) γ)
    by k nothing  l = tt
    by k (just x) (l , f) = leads-on k s (λ i x → q i (inr x)) (g γ) l , f
  leads (inᵗ g t) q ss γ gs = leads t (λ i x → q i (g i x)) ss γ gs

  means* εᵗ         q ss γ gs = tt
  means* (ts ▹ᵗ t)  q ss γ gs = means* ts (λ i x → q i (inl x)) ss γ gs , means t (λ i x → q i (inr x)) ss γ gs
  means* (in* g ts) q ss γ gs = means* ts (λ i x → q i (g i x)) ss γ gs
