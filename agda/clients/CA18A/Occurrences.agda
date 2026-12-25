{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA18A, which occurrence each answer is. For a session of CA11J.Rounds that began
-- with `by-rounds first t`, the certificate reads a derivation at each position of what was
-- served. These derivations, in the order of the answers, are a beginning of CA17A's sorted
-- list of all derivations of the tree (`occurrences`). So at every position the certificate
-- names the derivation that stands at the same place of that list (`named`), and it names
-- the same one however the requests were made (`same-place`). The word of the branches and
-- the value are then equal by projection (`certified-word`, `certified-value`).
--
-- Across two requests (`pages`) one thing has to be kept beside the session: which
-- derivation of the whole tree each one is that is left in it. `read-left` says it. The
-- session alone can't (CA18A.Controls.one-session).
module CA18A.Occurrences where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import Meaning.Demand using (Val; _yields_)
open import CA10A.Answers using (founded)
open import CA10J.Linked
open import CA11F.Machine using (length)
open import CA11F.Meaning using (++-assoc; ++-[])
open import CA14G.Machine using (module Keep)
open import CA14G.Demand as D using (Behind; opening; requests; requests-behind)
open import CA11J.Rounds hiding (more)
open import CA11J.RoundsCertified
open import CA17A.Sorting using (map; map-++; sort)
open import CA17A.Order using (Success; successes; cost; readings; read-values)
open import CA17A.Words using (Word; marked; word; word-once; mark-sorted)
open import CA17A.Served using (served-prefix; served-complete)
open import CA18A.Hidden using (landed-pairs)
open import CA18A.Labels
open import CA18A.Session
open Keep using (Search; now′)

private variable
  A B : Set
  v : A

------------------------------------------------------------------------
-- Places in a list

infix 5 _‼_
_‼_ : List A → Nat → Maybe A
[]       ‼ n     = nothing
(x ∷ xs) ‼ zero  = just x
(x ∷ xs) ‼ suc n = xs ‼ n

place : (xs : List A) → v ∈ xs → Nat
place (x ∷ xs) (inl _) = zero
place (x ∷ xs) (inr m) = suc (place xs m)

-- What a reader says of a position stands at its place in the readings.
reading-at : {R : A → Set} (xs : List A) (r : (v : A) → v ∈ xs → R v) (more : List (Σ A R)) (m : v ∈ xs) → (readings {D = R} xs r ++ more) ‼ place xs m ≡ just (v , r v m)
reading-at (x ∷ xs) r more (inl refl) = refl
reading-at (x ∷ xs) r more (inr m)    = reading-at xs (λ v m → r v (inr m)) more m

private
  just-once : {a b : A} → just a ≡ just b → a ≡ b
  just-once {a = a} e = cong (λ { (just x) → x ; nothing → a }) e

  behind : {a b : A} {as bs : List A} → a ∷ as ≡ b ∷ bs → (a ≡ b) × (as ≡ bs)
  behind {a = a} e = cong (λ { (x ∷ _) → x ; [] → a }) e , cong (λ { (_ ∷ xs) → xs ; [] → [] }) e

  -- What is said of a list by a function that keeps its elements apart is said of the list.
  prefix-of : (f : A → B) → ((x y : A) → f x ≡ f y → x ≡ y) → (xs ys : List A) (more : List B) → map f xs ≡ map f ys ++ more → Σ (List A) λ more′ → xs ≡ ys ++ more′
  prefix-of f once xs       []       more e = xs , refl
  prefix-of f once []       (y ∷ ys) more ()
  prefix-of f once (x ∷ xs) (y ∷ ys) more e = let m , e′ = prefix-of f once xs ys more (snd (behind e)) in m , joined (once x y (fst (behind e))) e′
    where
    joined : {a b : _} {as bs : List _} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
    joined refl refl = refl

  observed-readings : {R : A → Set} (f : Σ A R → B) (xs : List A) (r : (v : A) → v ∈ xs → R v) → observed xs (λ v m → f (v , r v m)) ≡ map f (readings {D = R} xs r)
  observed-readings f []       r = refl
  observed-readings f (x ∷ xs) r = cong (f (x , r x (inl refl)) ∷_) (observed-readings f xs (λ v m → r v (inr m)))

  projected : (f : A → B) (xs : List A) (n : Nat) {x : A} → xs ‼ n ≡ just x → map f xs ‼ n ≡ just (f x)
  projected f (x ∷ xs) zero    e = cong (λ { (just y) → just (f y) ; nothing → nothing }) e
  projected f (x ∷ xs) (suc n) e = projected f xs n e

  none-more : (xs ys : List A) → xs ++ ys ≡ xs → ys ≡ []
  none-more []       ys e = e
  none-more (x ∷ xs) ys e = none-more xs ys (snd (behind e))

------------------------------------------------------------------------
-- The certificate's account of a session is the stretch from its beginning

module _ (first : Nat) (t : Tree A) where

  -- At the beginning the whole tree is left, and nothing else.
  begins : Left (by-rounds first t) v → Derivation [] t v
  begins (inr (inl (inl d))) = d

  account-is : (rs : List Request) (x : (v ∈ fst (serve rs (by-rounds first t))) ⊎ Left (snd (serve rs (by-rounds first t))) v)
             → to (accounted first t rs) x ≡ begins (to (stretch rs (by-rounds first t)) x)
  account-is {v = v} rs = moved (fst (as-requests rs s)) (snd (as-requests rs s)) (D.accounted by-one first zero [] t (landed-pairs rs)) (requests-behind by-one (landed-pairs rs) (resumed s)) begun
    where
    s = by-rounds first t
    r = requests by-one (landed-pairs rs) (resumed s)
    begun : (x : (v ∈ D.given (fst r)) ⊎ Behind (now′ (snd r)) v) → to (D.accounted by-one first zero [] t (landed-pairs rs)) x ≡ begins (to (requests-behind by-one (landed-pairs rs) (resumed s)) x)
    begun x with to (requests-behind by-one (landed-pairs rs) (resumed s)) x
    ... | inr (inl (inl d)) = refl
    moved : {gs vs : List A} {z : Search A} {c : Session A} (e : gs ≡ vs) (l : z ≡ resumed c)
            (g : (v ∈ gs) ⊎ Behind (now′ z) v ≅ Derivation [] t v) (h : (v ∈ gs) ⊎ Behind (now′ z) v ≅ Left s v) → ((x : _) → to g x ≡ begins (to h x)) → (x : (v ∈ vs) ⊎ Left c v)
          → to (subst (λ vs → (v ∈ vs) ⊎ Left c v ≅ Derivation [] t v) e (subst (λ z → (v ∈ gs) ⊎ Behind (now′ z) v ≅ Derivation [] t v) l g)) x
          ≡ begins (to (subst (λ vs → (v ∈ vs) ⊎ Left c v ≅ Left s v) e (subst (λ z → (v ∈ gs) ⊎ Behind (now′ z) v ≅ Left s v) l h)) x)
    moved refl refl g h same = same

------------------------------------------------------------------------
-- The occurrences

module _ (first : Nat) (t : Tree A) where

  -- CA17A's order: all derivations of the tree, sorted stably by the larger of the first limit and the price.
  in-order : List (Success [] t)
  in-order = sort (λ o → max first (cost [] t o)) (successes [] t)

  labelled : Success [] t → Word × A
  labelled o = word [] t o , fst o

  labelled-once : (o p : Success [] t) → labelled o ≡ labelled p → o ≡ p
  labelled-once o p e = word-once [] t o p (cong fst e)

  private
    s₀ = by-rounds first t
    m₀ = by-rounds first (marked t)

    says : (v : A) → Left s₀ v → Word × A
    says v x = labelled (v , begins first t x)

    at-first : FollowsS s₀ m₀ says
    at-first = follows refl ((_,_ , refl , λ v d → refl) , tt) tt

    marks : (rs : List Request) → Σ (List (Word × A)) λ more → map labelled in-order ≡ fst (serve rs m₀) ++ more
    marks rs = let more , e = served-prefix first (marked t) rs in more , trans (sym (mark-sorted _,_ (max first) [] t)) e

  -- What the certificate reads at each position, and of what is left.
  read-given : (rs : List Request) (v : A) → v ∈ fst (serve rs s₀) → Derivation [] t v
  read-given rs v m = to (accounted first t rs) (inl m)

  read-left : (rs : List Request) (v : A) → Left (snd (serve rs s₀)) v → Derivation [] t v
  read-left rs v b = to (accounted first t rs) (inr b)

  private
    -- The labelled run has the words of the derivations that the certificate reads.
    whose : (rs : List Request) → fst (serve rs m₀) ≡ map labelled (readings {D = Derivation [] t} (fst (serve rs s₀)) (read-given rs))
    whose rs = trans (fst (serve-follows rs s₀ m₀ says at-first))
      (trans (observed-same (fst (serve rs s₀)) _ _ (λ v m → cong (λ d → labelled (v , d)) (sym (account-is first t rs (inl m))))) (observed-readings labelled _ (read-given rs)))

    left-whose : (rs : List Request) → FollowsS (snd (serve rs s₀)) (snd (serve rs m₀)) (λ v b → labelled (v , read-left rs v b))
    left-whose rs = follows-same _ _ _ _ (λ v b → cong (λ d → labelled (v , d)) (sym (account-is first t rs (inr b)))) (snd (serve-follows rs s₀ m₀ says at-first))

  -- The derivations of what was served, in the order in which it was served, are a beginning of that list.
  occurrences : (rs : List Request) → Σ (List (Success [] t)) λ more → in-order ≡ readings (fst (serve rs s₀)) (read-given rs) ++ more
  occurrences rs = let more , e = marks rs in prefix-of labelled labelled-once in-order _ more (trans e (cong (_++ more) (whose rs)))

  -- At each position.
  named : (rs : List Request) (m : v ∈ fst (serve rs s₀)) → in-order ‼ place _ m ≡ just (v , read-given rs v m)
  named rs m = let more , e = occurrences rs in trans (cong (_‼ place _ m) e) (reading-at _ (read-given rs) more m)

  -- A place in the answers has one derivation, whatever was asked for, before or after it.
  same-place : (rs rs′ : List Request) {v w : A} (m : v ∈ fst (serve rs s₀)) (n : w ∈ fst (serve rs′ s₀))
             → place _ m ≡ place _ n → _≡_ {A = Success [] t} (v , read-given rs v m) (w , read-given rs′ w n)
  same-place rs rs′ m n e = just-once (trans (sym (named rs m)) (trans (cong (in-order ‼_) e) (named rs′ n)))

  -- All of the list, when the session says that nothing is left.
  all-occurrences : (rs : List Request) → Exhausted (state-of (snd (serve rs s₀))) → readings (fst (serve rs s₀)) (read-given rs) ≡ in-order
  all-occurrences rs x = sym (trans e (trans (cong (readings (fst (serve rs s₀)) (read-given rs) ++_) nothing-more) (++-[] _)))
    where
    more = fst (occurrences rs)
    e    = snd (occurrences rs)
    values : fst (serve rs s₀) ++ map fst more ≡ fst (serve rs s₀)
    values = trans (cong (_++ map fst more) (sym (read-values _ (read-given rs))))
      (trans (sym (map-++ fst (readings _ (read-given rs)) more)) (trans (cong (map fst) (sym e)) (sym (served-complete first t rs x))))
    empty : (xs : List (Success [] t)) → map fst xs ≡ [] → xs ≡ []
    empty [] e = refl
    empty (_ ∷ _) ()
    nothing-more : more ≡ []
    nothing-more = empty more (none-more _ _ values)

  ----------------------------------------------------------------------
  -- Two lists of requests, one after the other. The first leaves a session, and `read-left`
  -- says which derivation of the tree each one is that is left in it. The second is then
  -- read through it, and its occurrences go on where those of the first end.

  read-on : (rs rs′ : List Request) (v : A) → v ∈ fst (serve rs′ (snd (serve rs s₀))) → Derivation [] t v
  read-on rs rs′ v m = read-left rs v (to (stretch rs′ (snd (serve rs s₀))) (inl m))

  page : (rs : List Request) → List (Success [] t)
  page rs = readings (fst (serve rs s₀)) (read-given rs)

  next-page : (rs rs′ : List Request) → List (Success [] t)
  next-page rs rs′ = readings (fst (serve rs′ (snd (serve rs s₀)))) (read-on rs rs′)

  pages : (rs rs′ : List Request) → Σ (List (Success [] t)) λ more → in-order ≡ page rs ++ (next-page rs rs′ ++ more)
  pages rs rs′ = let more , e = marks (rs ++ rs′)
                     rest , f = prefix-of labelled labelled-once in-order (page rs ++ next-page rs rs′) more (trans e (cong (_++ more) split))
                 in rest , trans f (++-assoc (page rs) (next-page rs rs′) rest)
    where
    split : fst (serve (rs ++ rs′) m₀) ≡ map labelled (page rs ++ next-page rs rs′)
    split = trans (cong fst (serve-++ rs rs′ m₀)) (trans (joined (whose rs)
        (trans (fst (serve-follows rs′ (snd (serve rs s₀)) (snd (serve rs m₀)) _ (left-whose rs))) (observed-readings labelled _ (read-on rs rs′))))
      (sym (map-++ labelled (page rs) (next-page rs rs′))))
      where
      joined : {as bs cs ds : List (Word × A)} → as ≡ cs → bs ≡ ds → as ++ bs ≡ cs ++ ds
      joined refl refl = refl

  -- A position of the second page stands as many places further as the first page is long.
  named-on : (rs rs′ : List Request) (m : v ∈ fst (serve rs′ (snd (serve rs s₀)))) → in-order ‼ (length (fst (serve rs s₀)) + place _ m) ≡ just (v , read-on rs rs′ v m)
  named-on rs rs′ m = let more , e = pages rs rs′ in
    trans (cong (_‼ (length (fst (serve rs s₀)) + place _ m)) e) (trans (skip (fst (serve rs s₀)) (read-given rs) (next-page rs rs′ ++ more) (place _ m)) (reading-at _ (read-on rs rs′) more m))
    where
    skip : (xs : List A) (r : (v : A) → v ∈ xs → Derivation [] t v) (ys : List (Success [] t)) (n : Nat) → (readings xs r ++ ys) ‼ (length xs + n) ≡ ys ‼ n
    skip []       r ys n = refl
    skip (x ∷ xs) r ys n = skip xs (λ v m → r v (inr m)) ys n

  -- It is what the certificate of all the requests together reads there.
  as-one : (rs rs′ : List Request) {v w : A} (m : v ∈ fst (serve rs′ (snd (serve rs s₀)))) (n : w ∈ fst (serve (rs ++ rs′) s₀))
         → length (fst (serve rs s₀)) + place _ m ≡ place _ n → _≡_ {A = Success [] t} (v , read-on rs rs′ v m) (w , read-given (rs ++ rs′) w n)
  as-one rs rs′ m n e = just-once (trans (sym (named-on rs rs′ m)) (trans (cong (in-order ‼_) e) (named (rs ++ rs′) n)))

------------------------------------------------------------------------
-- The certificate of CA11J.RoundsCertified

module _ (p : Linked) (first : Nat) (rs : List Request) where

  private
    out = fst (serve rs (by-rounds first (shape p)))

  -- `reads` is the certificate's reader in the tree.
  certified : {v : Val (ty p)} (m : v ∈ out) → in-order first (shape p) ‼ place out m ≡ just (v , reads p first rs m)
  certified m = named first (shape p) rs m

  -- By projection: the branches, and the value.
  certified-word : {v : Val (ty p)} (m : v ∈ out) → map (word [] (shape p)) (in-order first (shape p)) ‼ place out m ≡ just (word [] (shape p) (v , reads p first rs m))
  certified-word m = projected (word [] (shape p)) (in-order first (shape p)) (place out m) (certified m)

  certified-value : {v : Val (ty p)} (m : v ∈ out) → map fst (in-order first (shape p)) ‼ place out m ≡ just v
  certified-value m = projected fst (in-order first (shape p)) (place out m) (certified m)

  -- And in the source program: the same place in the list of its derivations.
  in-source : Success [] (shape p) → Σ (Val (ty p)) (_yields_ {ty p} (source p))
  in-source (v , d) = v , from (link p v) d

  certified-source : {v : Val (ty p)} (m : v ∈ out) → map in-source (in-order first (shape p)) ‼ place out m ≡ just (v , founded (answers-by-rounds p first rs) m)
  certified-source m = projected in-source (in-order first (shape p)) (place out m) (certified m)
