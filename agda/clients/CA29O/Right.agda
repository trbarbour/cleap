{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA29O: the check takes exactly one page for each question, the slice of the answers.
-- That holds for every question about coins worth 1 and p + 2, and so for the generated
-- `change`, whatever the start, the length and the fuel are.
module CA29O.Right where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime hiding (sound)
open import CA11H.Workload using (tied; result)
open import CA13D.Arithmetic using (_≤ᵇ_)
open import CA13D.Draws using (request; request-status; ended)
open import CA13D.General using (size)
open import CA25M.Right using (change-is)
open import CA25M.Updates using (skip)
open import CA28K.Check using (checks; none-at; opposite; same-status)
open import CA28K.Right using (at; module Against)
open import CA29O.Page
open import Agda.Builtin.Nat using (_==_)

private
  variable
    A : Set

  both-true : (d e : Bool) → (d && e) ≡ true → (d ≡ true) × (e ≡ true)
  both-true true e h = refl , h

  no : false ≡ true → ⊥
  no ()

  passed : (d : Bool) (f : Refusal) (o : Maybe Refusal) → first-of d f o ≡ nothing → (d ≡ true) × (o ≡ nothing)
  passed true  f o h = refl , h
  passed false f o ()

  passes : {d : Bool} {f : Refusal} {o : Maybe Refusal} → d ≡ true → o ≡ nothing → first-of d f o ≡ nothing
  passes refl h = h

  ==-to : (m n : Nat) → (m == n) ≡ true → m ≡ n
  ==-to zero    zero    h = refl
  ==-to zero    (suc n) ()
  ==-to (suc m) zero    ()
  ==-to (suc m) (suc n) h = cong suc (==-to m n h)

  ==-self : (n : Nat) → (n == n) ≡ true
  ==-self zero    = refl
  ==-self (suc n) = ==-self n

  bool-to : (d e : Bool) → same-bool d e ≡ true → d ≡ e
  bool-to true  true  h = refl
  bool-to true  false ()
  bool-to false false h = refl
  bool-to false true  ()

  bool-self : (d : Bool) → same-bool d d ≡ true
  bool-self true  = refl
  bool-self false = refl

  status-to : (s z : Status) → same-status s z ≡ true → s ≡ z
  status-to cut       cut       h = refl
  status-to cut       exhausted ()
  status-to exhausted cut       ()
  status-to exhausted exhausted h = refl

  status-self : (s : Status) → same-status s s ≡ true
  status-self cut       = refl
  status-self exhausted = refl

------------------------------------------------------------------------
-- The labels

question-to : (q r : Question) → same-question q r ≡ true → q ≡ r
question-to (asks p t b c f s m) (asks p′ t′ b′ c′ f′ s′ m′) h =
  let p= , h₁ = both-true (p == p′) _ h
      t= , h₂ = both-true (t == t′) _ h₁
      b= , h₃ = both-true (b == b′) _ h₂
      c= , h₄ = both-true (c == c′) _ h₃
      f= , h₅ = both-true (f == f′) _ h₄
      s= , m= = both-true (s == s′) _ h₅
  in trans (cong (λ p → asks p t b c f s m) (==-to p p′ p=)) (trans (cong (λ t → asks p′ t b c f s m) (==-to t t′ t=))
    (trans (cong (λ b → asks p′ t′ b c f s m) (==-to b b′ b=)) (trans (cong (λ c → asks p′ t′ b′ c f s m) (==-to c c′ c=))
    (trans (cong (λ f → asks p′ t′ b′ c′ f s m) (==-to f f′ f=)) (trans (cong (λ s → asks p′ t′ b′ c′ f′ s m) (==-to s s′ s=))
    (cong (asks p′ t′ b′ c′ f′ s′) (==-to m m′ m=)))))))

question-self : (q : Question) → same-question q q ≡ true
question-self (asks p t b c f s m) = and (==-self p) (and (==-self t) (and (==-self b) (and (==-self c) (and (==-self f) (and (==-self s) (==-self m))))))
  where
  and : {d e : Bool} → d ≡ true → e ≡ true → (d && e) ≡ true
  and refl h = h

------------------------------------------------------------------------
-- Lists

private
  nothing-more : (vs : List A) → vs ++ [] ≡ vs
  nothing-more []       = refl
  nothing-more (v ∷ vs) = cong (v ∷_) (nothing-more vs)

  -- A full page is the first part, whatever follows.
  take-full : (vs ws : List A) → take (size vs) (vs ++ ws) ≡ vs
  take-full []       ws = refl
  take-full (v ∷ vs) ws = cong (v ∷_) (take-full vs ws)

  -- And so is a page after which nothing follows.
  take-all : (n : Nat) (vs : List A) → size vs ≤ n → take n vs ≡ vs
  take-all zero    []       l = refl
  take-all (suc n) []       l = refl
  take-all (suc n) (v ∷ vs) l = cong (v ∷_) (take-all n vs l)

  fits-to : (n : Nat) (vs : List A) → fits n vs ≡ true → size vs ≤ n
  fits-to n       []       h = tt
  fits-to zero    (_ ∷ _)  ()
  fits-to (suc n) (_ ∷ vs) h = fits-to n vs h

  take-fits : (n : Nat) (vs : List A) → fits n (take n vs) ≡ true
  take-fits zero    vs       = refl
  take-fits (suc n) []       = refl
  take-fits (suc n) (v ∷ vs) = take-fits n vs

  take-rest : (n : Nat) (vs : List A) → vs ≡ take n vs ++ skip (size (take n vs)) vs
  take-rest zero    vs       = refl
  take-rest (suc n) []       = refl
  take-rest (suc n) (v ∷ vs) = cong (v ∷_) (take-rest n vs)

  skip-skip : (i j : Nat) (vs : List A) → skip j (skip i vs) ≡ skip (i + j) vs
  skip-skip zero    j       vs       = refl
  skip-skip (suc i) zero    []       = refl
  skip-skip (suc i) (suc j) []       = refl
  skip-skip (suc i) j       (v ∷ vs) = skip-skip i j vs

  none-after : (vs : List A) → any vs ≡ false → vs ≡ []
  none-after []       h = refl
  none-after (v ∷ vs) ()

  -- A slice is full, or nothing follows it.
  full-or-last : (n : Nat) (vs : List A) → ((size (take n vs) == n) || opposite (any (skip (size (take n vs)) vs))) ≡ true
  full-or-last zero    vs       = refl
  full-or-last (suc n) []       = refl
  full-or-last (suc n) (v ∷ vs) = full-or-last n vs

  any-at : (i : Nat) (vs : List A) → (at i vs ≡ nothing → any (skip i vs) ≡ false) × ((v : A) → at i vs ≡ just v → any (skip i vs) ≡ true)
  any-at zero    []       = (λ _ → refl) , λ v ()
  any-at (suc i) []       = (λ _ → refl) , λ v ()
  any-at zero    (w ∷ vs) = (λ ()) , λ v h → refl
  any-at (suc i) (w ∷ vs) = any-at i vs

-- Two pages, where the second begins with the next number of the first, are one longer page.
joined : (m n : Nat) (vs : List A) → take m vs ++ take n (skip (size (take m vs)) vs) ≡ take (m + n) vs
joined zero    n       vs       = refl
joined (suc m) zero    []       = refl
joined (suc m) (suc n) []       = refl
joined (suc m) n       (v ∷ vs) = cong (v ∷_) (joined m n vs)

------------------------------------------------------------------------
-- Any search with these answers

module Pages (p t b c fuel : Nat) (o : Outcome (Nat × Nat)) (is : o ≡ request (suc p) t b c fuel) where
  open Against p t b c fuel o is

  private
    -- One check tells whether there is a row with this number.
    more-is : (i : Nat) → opposite (none-at p t b c fuel i) ≡ any (skip i (answers o))
    more-is i = by (at i (answers o)) refl
      where
      turned : {d : Bool} → d ≡ false → opposite d ≡ true
      turned refl = refl
      by : (r : Maybe (Nat × Nat)) → at i (answers o) ≡ r → opposite (none-at p t b c fuel i) ≡ any (skip i (answers o))
      by nothing  e = trans (cong opposite (none-from i e)) (sym (fst (any-at i (answers o)) e))
      by (just v) e = trans (turned (there (none-at p t b c fuel i) refl)) (sym (snd (any-at i (answers o)) v e))
        where
        there : (d : Bool) → none-at p t b c fuel i ≡ d → none-at p t b c fuel i ≡ false
        there false h = h
        there true  h = ⊥-elim (just-not (trans (sym (none-right i h)) e))
          where
          just-not : {v : Nat × Nat} → nothing ≡ just v → ⊥
          just-not ()

    opposite-twice : (d : Bool) → opposite (opposite d) ≡ d
    opposite-twice true  = refl
    opposite-twice false = refl

    none-is : (i : Nat) → none-at p t b c fuel i ≡ opposite (any (skip i (answers o)))
    none-is i = trans (sym (opposite-twice (none-at p t b c fuel i))) (cong opposite (more-is i))

    ended-is : status o ≡ ended ((b + c) ≤ᵇ fuel)
    ended-is = trans (cong status is) (request-status (suc p) t b c fuel)

  module _ (start most : Nat) where
    private
      asked : Question
      asked = asks p t b c fuel start most

      -- Checked rows that are full, or that nothing follows, are the slice.
      slice : (rows : List (Nat × Nat)) → checks p t b c fuel start rows ≡ true → size rows ≤ most
            → ((size rows == most) || none-at p t b c fuel (start + size rows)) ≡ true → rows ≡ take most (skip start (answers o))
      slice rows k l h = by (size rows == most) refl
        where
        rest : List (Nat × Nat)
        rest = skip (start + size rows) (answers o)
        whole : skip start (answers o) ≡ rows ++ rest
        whole = range start rows k
        by : (d : Bool) → (size rows == most) ≡ d → rows ≡ take most (skip start (answers o))
        by true  e = sym (trans (cong (take most) whole) (subst (λ n → take n (rows ++ rest) ≡ rows) (==-to (size rows) most e) (take-full rows rest)))
        by false e = sym (trans (cong (take most) (trans whole (trans (cong (rows ++_) last) (nothing-more rows)))) (take-all most rows l))
          where
          last : rest ≡ []
          last = none-after rest (trans (sym (more-is (start + size rows))) (cong opposite (subst (λ d → (d || none-at p t b c fuel (start + size rows)) ≡ true) e h)))

    -- What is accepted is that page, with its label, its next number and both its answers.
    accepted-page : (g : Page) → verdict asked g ≡ nothing → g ≡ cut-out asked o
    accepted-page (page about rows next more end) h =
      let q , h₁ = passed (same-question about asked) _ _ h
          l , h₂ = passed (fits most rows) _ _ h₁
          k , h₃ = passed (checks p t b c fuel start rows) _ _ h₂
          n , h₄ = passed (next == (start + size rows)) _ _ h₃
          e , h₅ = passed (same-status end (ended ((b + c) ≤ᵇ fuel))) _ _ h₄
          f , h₆ = passed ((size rows == most) || none-at p t b c fuel (start + size rows)) _ _ h₅
          m , _  = passed (same-bool more (opposite (none-at p t b c fuel (start + size rows)))) _ _ h₆
          rows-are = slice rows k (fits-to most rows l) f
      in trans (cong (λ q → page q rows next more end) (question-to about asked q))
        (trans (cong (λ n → page asked rows n more end) (==-to next (start + size rows) n))
        (trans (cong (λ m → page asked rows (start + size rows) m end) (trans (bool-to more _ m) (more-is (start + size rows))))
        (trans (cong (page asked rows (start + size rows) (any (skip (start + size rows) (answers o)))) (trans (status-to end _ e) (sym ended-is)))
               (cong (λ rows → page asked rows (start + size rows) (any (skip (start + size rows) (answers o))) (status o)) rows-are))))

    -- And that page is accepted.
    page-accepted : verdict asked (cut-out asked o) ≡ nothing
    page-accepted =
      passes (question-self asked)
      (passes (take-fits most (skip start (answers o)))
      (passes (range-from start rows (skip (size rows) (skip start (answers o))) (take-rest most (skip start (answers o))))
      (passes (==-self (start + size rows))
      (passes (trans (cong (same-status (status o)) (sym ended-is)) (status-self (status o)))
      (passes (trans (cong ((size rows == most) ||_) (none-is (start + size rows)))
                (trans (cong (λ vs → (size rows == most) || opposite (any vs)) (sym (skip-skip start (size rows) (answers o)))) (full-or-last most (skip start (answers o)))))
      (passes (trans (cong (same-bool (any (skip (start + size rows) (answers o)))) (more-is (start + size rows))) (bool-self (any (skip (start + size rows) (answers o))))) refl))))))
      where
      rows : List (Nat × Nat)
      rows = take most (skip start (answers o))

------------------------------------------------------------------------
-- The generated `change`: x ones and y twos

module Change (t b c fuel : Nat) = Pages 0 t b c fuel (result tied t b c fuel) (change-is t b c fuel)
