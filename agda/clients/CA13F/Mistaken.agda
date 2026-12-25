{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13F, regression cases: declarations in which the mistakes of Wrong are written on
-- purpose. So the generator, which is right here, gives the terms and the programs that a
-- faulty one would give for `change`. For each: its term is the wrong one, that isn't the
-- intended one, and the first request, by size, at which a client can see it. `nothing`
-- means that no request up to that size tells them apart.
module CA13F.Mistaken where

open import Kics.Base
open import Kics.Bag using (cong)
open import Kics.Source
open import Kics.Runtime using (Supply)
open import Kics.Examples
open import Link.Certify
open import Meaning.Demand using (Exp; var; zeroᵉ; sucᵉ; pairᵉ; _⁇ᵉ_; failᵉ; bindᵉ; call; rec; Args; ε; _▹_; Var; here; there)
open import CA11H.Workload
open import CA13F.Look
open import CA13F.Requests
open import CA13F.Observed using (change-run; redrawn-run)
import CA13F.Spec as Spec
import CA13F.Wrong as Wrong

------------------------------------------------------------------------
-- Declarations with the mistakes

outer-as-inner exchanged bounds-exchanged all-redrawn twos-first regrouped redrawn-exchanged redrawn-outer-as-inner redrawn-bounds-exchanged level level-exchanged : Nat → Nat → Nat → Pair
outer-as-inner t b c   = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (y + (y + y))) (pair y y))
exchanged t b c        = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (y + (x + x))) (pair y x))
bounds-exchanged t b c = bind x ⇐ upTo c inn (bind y ⇐ upTo b inn settled (minus t (x + (y + y))) (pair x y))
all-redrawn t b c      = settled (minus t (fresh (upTo b) + (fresh (upTo c) + fresh (upTo c)))) (pair (fresh (upTo b)) (fresh (upTo c)))
twos-first t b c       = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t ((y + y) + x)) (pair x y))
regrouped t b c        = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t ((x + y) + y)) (pair x y))
redrawn-exchanged t b c      = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (fresh (upTo b) + (x + x))) (pair y x))
redrawn-outer-as-inner t b c = bind x ⇐ upTo b inn (bind y ⇐ upTo c inn settled (minus t (fresh (upTo b) + (y + y))) (pair y y))
redrawn-bounds-exchanged t b c = bind x ⇐ upTo c inn (bind y ⇐ upTo b inn settled (minus t (fresh (upTo b) + (y + y))) (pair x y))
level t b c           = bind x ⇐ t inn (bind y ⇐ t inn pair x y)
level-exchanged t b c = bind x ⇐ t inn (bind y ⇐ t inn pair y x)

unquoteDecl outer-as-innerᴸ outer-as-innerᴱ R₁ = certify coin-links (quote outer-as-inner) outer-as-innerᴸ outer-as-innerᴱ R₁
unquoteDecl exchangedᴸ exchangedᴱ R₂ = certify R₁ (quote exchanged) exchangedᴸ exchangedᴱ R₂
unquoteDecl bounds-exchangedᴸ bounds-exchangedᴱ R₃ = certify R₂ (quote bounds-exchanged) bounds-exchangedᴸ bounds-exchangedᴱ R₃
unquoteDecl all-redrawnᴸ all-redrawnᴱ R₄ = certify R₃ (quote all-redrawn) all-redrawnᴸ all-redrawnᴱ R₄
unquoteDecl twos-firstᴸ twos-firstᴱ R₅ = certify R₄ (quote twos-first) twos-firstᴸ twos-firstᴱ R₅
unquoteDecl regroupedᴸ regroupedᴱ R₆ = certify R₅ (quote regrouped) regroupedᴸ regroupedᴱ R₆
unquoteDecl redrawn-exchangedᴸ redrawn-exchangedᴱ R₇ = certify R₆ (quote redrawn-exchanged) redrawn-exchangedᴸ redrawn-exchangedᴱ R₇
unquoteDecl redrawn-outer-as-innerᴸ redrawn-outer-as-innerᴱ R₈ = certify R₇ (quote redrawn-outer-as-inner) redrawn-outer-as-innerᴸ redrawn-outer-as-innerᴱ R₈
unquoteDecl levelᴸ levelᴱ R₉ = certify R₈ (quote level) levelᴸ levelᴱ R₉
unquoteDecl level-exchangedᴸ level-exchangedᴱ R₁₀ = certify R₉ (quote level-exchanged) level-exchangedᴸ level-exchangedᴱ R₁₀
unquoteDecl redrawn-bounds-exchangedᴸ redrawn-bounds-exchangedᴱ R₁₁ = certify R₁₀ (quote redrawn-bounds-exchanged) redrawn-bounds-exchangedᴸ redrawn-bounds-exchangedᴱ R₁₁

mistaken-links : Registry
mistaken-links = R₁₁

-- Each is the wrong term.
_ : termFor mistaken-links outer-as-inner ≡ Wrong.outer-as-inner
_ = refl
_ : termFor mistaken-links exchanged ≡ Wrong.exchanged
_ = refl
_ : termFor mistaken-links bounds-exchanged ≡ Wrong.bounds-exchanged
_ = refl
_ : termFor mistaken-links all-redrawn ≡ Wrong.all-redrawn
_ = refl
_ : termFor mistaken-links twos-first ≡ Wrong.twos-first
_ = refl
_ : termFor mistaken-links regrouped ≡ Wrong.regrouped
_ = refl
_ : termFor mistaken-links redrawn-exchanged ≡ Wrong.redrawn-exchanged
_ = refl
_ : termFor mistaken-links redrawn-outer-as-inner ≡ Wrong.redrawn-outer-as-inner
_ = refl
_ : termFor mistaken-links redrawn-bounds-exchanged ≡ Wrong.redrawn-bounds-exchanged
_ = refl
_ : termFor mistaken-links level ≡ Wrong.level
_ = refl
_ : termFor mistaken-links level-exchanged ≡ Wrong.level-exchanged
_ = refl

------------------------------------------------------------------------
-- No wrong term is the intended one. `marks` writes a term down from left to right: each
-- variable by the number of binders between it and its origin, and where calls begin and
-- end. What a call goes to is left out.

data Mark : Set where
  read       : Nat → Mark
  begin end  : Mark
  binds      : Mark
  another    : Mark

distance : ∀ {Γ τ} → Var Γ τ → Nat
distance here      = zero
distance (there x) = suc (distance x)

marks  : ∀ {Γ τ} → Exp Γ τ → List Mark
marks* : ∀ {Γ Δ} → Args Γ Δ → List Mark
marks (var x)     = read (distance x) ∷ []
marks zeroᵉ       = another ∷ []
marks (sucᵉ e)    = another ∷ marks e
marks (pairᵉ a b) = marks a ++ marks b
marks (a ⁇ᵉ b)    = another ∷ marks a ++ marks b
marks failᵉ       = another ∷ []
marks (bindᵉ e b) = binds ∷ marks e ++ marks b
marks (call f as) = begin ∷ marks* as ++ end ∷ []
marks (rec e z s) = another ∷ marks e ++ marks z ++ marks s
marks* ε          = []
marks* (as ▹ a)   = marks* as ++ marks a

-- The guard's first argument is t (4), then x (1), y (0), y (0); the fields are x (1) and y (0).
change-marks : marks Spec.change ≡
  binds ∷ begin ∷ read 1 ∷ end ∷ binds ∷ begin ∷ read 1 ∷ end ∷
  begin ∷ begin ∷ read 4 ∷ begin ∷ read 1 ∷ begin ∷ read 0 ∷ read 0 ∷ end ∷ end ∷ end ∷ read 1 ∷ read 0 ∷ end ∷ []
change-marks = refl
-- The first number of the sum is drawn up to b (3) instead.
redrawn-marks : marks Spec.redrawn ≡
  binds ∷ begin ∷ read 1 ∷ end ∷ binds ∷ begin ∷ read 1 ∷ end ∷
  begin ∷ begin ∷ read 4 ∷ begin ∷ begin ∷ read 3 ∷ end ∷ begin ∷ read 0 ∷ read 0 ∷ end ∷ end ∷ end ∷ read 1 ∷ read 0 ∷ end ∷ []
redrawn-marks = refl

private
  by-marks : {Γ : _} {τ : _} {e f : Exp Γ τ} → (marks e ≡ marks f → ⊥) → e ≡ f → ⊥
  by-marks differ same = differ (cong marks same)

not-outer-as-inner : Spec.change ≡ Wrong.outer-as-inner → ⊥
not-outer-as-inner = by-marks λ ()
not-exchanged : Spec.change ≡ Wrong.exchanged → ⊥
not-exchanged = by-marks λ ()
not-bounds-exchanged : Spec.change ≡ Wrong.bounds-exchanged → ⊥
not-bounds-exchanged = by-marks λ ()
not-all-redrawn : Spec.change ≡ Wrong.all-redrawn → ⊥
not-all-redrawn = by-marks λ ()
not-redrawn : Spec.change ≡ Spec.redrawn → ⊥
not-redrawn = by-marks λ ()
not-twos-first : Spec.change ≡ Wrong.twos-first → ⊥
not-twos-first = by-marks λ ()
not-regrouped : Spec.change ≡ Wrong.regrouped → ⊥
not-regrouped = by-marks λ ()
not-level-exchanged : Wrong.level ≡ Wrong.level-exchanged → ⊥
not-level-exchanged = by-marks λ ()
redrawn-not-exchanged : Spec.redrawn ≡ Wrong.redrawn-exchanged → ⊥
redrawn-not-exchanged = by-marks λ ()
redrawn-not-outer-as-inner : Spec.redrawn ≡ Wrong.redrawn-outer-as-inner → ⊥
redrawn-not-outer-as-inner = by-marks λ ()
redrawn-not-bounds-exchanged : Spec.redrawn ≡ Wrong.redrawn-bounds-exchanged → ⊥
redrawn-not-bounds-exchanged = by-marks λ ()
redrawn-not-all-redrawn : Spec.redrawn ≡ Wrong.all-redrawn → ⊥
redrawn-not-all-redrawn = by-marks λ ()

------------------------------------------------------------------------
-- What a client sees of `change` and then of the mistaken one, at the first request that
-- tells them apart: `ask t b c fuel`. The first line of each pair looks at everything, and
-- the second one only at the bag of an ended search.

private
  -- of the 715 requests of size 9 at most
  from-change from-redrawn : Agree → (Supply → Natᴸ → Natᴸ → Natᴸ → Pairᴸ) → First
  from-change  agree f = first-apart agree change-run (account f) 0 10
  from-redrawn agree f = first-apart agree redrawn-run (account f) 0 10

_ : from-change exactly outer-as-innerᴸ ≡ just (ask 0 1 0 0 , ([] , false) , ((0 , 0) ∷ [] , true))
_ = refl
_ : from-change as-bags outer-as-innerᴸ ≡ just (ask 1 1 0 1 , ((1 , 0) ∷ [] , true) , ([] , true))
_ = refl

_ : from-change exactly exchangedᴸ ≡ just (ask 1 0 1 1 , ([] , true) , ((1 , 0) ∷ [] , true))
_ = refl
_ : from-change as-bags exchangedᴸ ≡ just (ask 1 0 1 1 , ([] , true) , ((1 , 0) ∷ [] , true))
_ = refl

_ : from-change exactly bounds-exchangedᴸ ≡ just (ask 1 0 1 1 , ([] , true) , ((1 , 0) ∷ [] , true))
_ = refl
_ : from-change as-bags bounds-exchangedᴸ ≡ just (ask 1 0 1 1 , ([] , true) , ((1 , 0) ∷ [] , true))
_ = refl

_ : from-change exactly all-redrawnᴸ ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ([] , false))
_ = refl
_ : from-change as-bags all-redrawnᴸ ≡ just (ask 0 1 0 2 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl

_ : from-change exactly redrawnᴸ ≡ just (ask 0 1 0 1 , ((0 , 0) ∷ [] , true) , ([] , false))
_ = refl
_ : from-change as-bags redrawnᴸ ≡ just (ask 0 1 0 2 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl

_ : from-redrawn exactly redrawn-exchangedᴸ ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl
_ : from-redrawn as-bags redrawn-exchangedᴸ ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl
_ : from-redrawn exactly redrawn-outer-as-innerᴸ ≡ just (ask 0 1 0 1 , ([] , false) , ((0 , 0) ∷ [] , true))
_ = refl
_ : from-redrawn as-bags redrawn-outer-as-innerᴸ ≡ just (ask 0 1 0 2 , ((1 , 0) ∷ (0 , 0) ∷ [] , true) , ((0 , 0) ∷ [] , true))
_ = refl
_ : from-redrawn exactly redrawn-bounds-exchangedᴸ ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl
_ : from-redrawn as-bags redrawn-bounds-exchangedᴸ ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ((1 , 0) ∷ (0 , 0) ∷ [] , true))
_ = refl
_ : from-redrawn exactly all-redrawnᴸ ≡ just (ask 0 0 1 1 , ((0 , 0) ∷ [] , true) , ([] , false))
_ = refl
_ : from-redrawn as-bags all-redrawnᴸ ≡ just (ask 0 0 1 3 , ((0 , 0) ∷ [] , true) , ((0 , 1) ∷ (0 , 0) ∷ [] , true))
_ = refl

------------------------------------------------------------------------
-- Where answers tie and syntax doesn't

-- Another order of the sum changes the order of the answers, and no bag.
_ : from-change exactly twos-firstᴸ ≡ just (ask 2 2 1 3 , ((2 , 0) ∷ (0 , 1) ∷ [] , true) , ((0 , 1) ∷ (2 , 0) ∷ [] , true))
_ = refl
_ : from-change as-bags twos-firstᴸ ≡ nothing
_ = refl
-- Another grouping changes nothing that these requests can see. This is a finite test.
_ : from-change exactly regroupedᴸ ≡ nothing
_ = refl

-- With equal bounds the exchange of the bounds can't be seen at all: for every target and
-- bound it is the same lifted value. So a test needs bounds that differ.
equal-bounds : (s : Supply) (t b : Natᴸ) → bounds-exchangedᴸ s t b b ≡ changeᴸ s t b b
equal-bounds s t b = refl

-- And a binder can be wrong where NO run shows it: both numbers come from the same parameter.
same-program : levelᴸ ≡ level-exchangedᴸ
same-program = refl
