{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA24D, the notes of CA23C with the evidence in them. For a certified program and a
-- session of CA11J.Rounds after any requests, the notes of the labelled search are the
-- projection of notes that have a source derivation at each answer (`evidence`), and of no
-- others (`evidence-once`). The answers of these are the stretch of the source evidence that
-- begins where the requests ended. With the values only, they are the plain search's notes.
module CA24D.Notes where

open import Kics.Base
open import Kics.Bag using (sym; trans; cong; subst)
open import Kics.Runtime
open import CA10J.Linked
open import CA11F.Machine using (Item; item; length)
open import CA11F.Meaning using (++-assoc; ++-[])
open import CA11J.Rounds
open import CA14G.Machine using (Waiting; waits)
open import CA17A.Served using (served-prefix)
open import CA17A.Sorting using (map)
open import CA17A.Words using (change; itemᶠ; waitingᶠ)
open import CA19I.Stores using (Origin; origins)
open import CA19J.Runs using (stepped; stepped-+; serve-is; spent; in-one)
open import CA23C.Origins using (labelled; map-notes; mapped-session; notes-map)
open import CA23C.Trace
open import CA24D.Pages
open import CA24D.Projection

private variable
  A B C : Set

answers-in : Trace A → List A
answers-in ended        = []
answers-in going        = []
answers-in (silent t)   = answers-in t
answers-in (yields v t) = v ∷ answers-in t

------------------------------------------------------------------------
-- The answers of the notes are those of the transitions

answers-are : (q : Nat) (x : Session A) → answers-in (trace q x) ≡ fst (stepped q x)
answers-are zero    x@(session [] [])      = refl
answers-are zero    x@(session [] (_ ∷ _)) = refl
answers-are zero    x@(session (_ ∷ _) _)  = refl
answers-are {A = A} (suc q) x@(session [] []) = over (suc q)
  where
  over : (q : Nat) → [] ≡ fst (stepped {A = A} q (session [] []))
  over zero    = refl
  over (suc q) = over q
answers-are (suc q) x@(session [] ws@(_ ∷ _)) = trans (answers-are q _) (sym (cong fst (stepped-+ 1 q x)))
answers-are (suc q) x@(session (item n δ (ret v) ∷ k) ws) = trans (cong (v ∷_) (answers-are q _)) (sym (cong fst (stepped-+ 1 q x)))
answers-are (suc q) x@(session (item n δ fail ∷ k) ws) = trans (answers-are q _) (sym (cong fst (stepped-+ 1 q x)))
answers-are (suc q) x@(session (item zero δ (choice i l r) ∷ k) ws) = trans by (sym (cong fst (stepped-+ 1 q x)))
  where
  by : answers-in (add (fst (stepped 1 x)) (trace q (snd (stepped 1 x)))) ≡ fst (stepped 1 x) ++ fst (stepped q (snd (stepped 1 x)))
  by with decided i δ
  ... | just false = answers-are q _
  ... | just true  = answers-are q _
  ... | nothing    = answers-are q _
answers-are (suc q) x@(session (item (suc m) δ (choice i l r) ∷ k) ws) = trans by (sym (cong fst (stepped-+ 1 q x)))
  where
  by : answers-in (add (fst (stepped 1 x)) (trace q (snd (stepped 1 x)))) ≡ fst (stepped 1 x) ++ fst (stepped q (snd (stepped 1 x)))
  by with decided i δ
  ... | just false = answers-are q _
  ... | just true  = answers-are q _
  ... | nothing    = answers-are q _

------------------------------------------------------------------------
-- Notes and lists of answers

private
  behind : {a b : A} {as bs : List A} → a ∷ as ≡ b ∷ bs → (a ≡ b) × (as ≡ bs)
  behind {a = a} e = cong (λ { (x ∷ _) → x ; [] → a }) e , cong (λ { (_ ∷ xs) → xs ; [] → [] }) e

  joined : {a b : A} {as bs : List A} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
  joined refl refl = refl

  one-more-answer : {a b : A} {t u : Trace A} → a ≡ b → t ≡ u → yields a t ≡ yields b u
  one-more-answer refl refl = refl

-- Notes whose answers are projections, with the originals put back.
filled : (f : B → A) (t : Trace A) (xs : List B) → answers-in t ≡ map f xs → Σ (Trace B) λ e → (map-notes f e ≡ t) × (answers-in e ≡ xs)
filled f ended        []       h  = ended , refl , refl
filled f ended        (_ ∷ _)  ()
filled f going        []       h  = going , refl , refl
filled f going        (_ ∷ _)  ()
filled f (silent t)   xs       h  = let e , is , as = filled f t xs h in silent e , cong silent is , as
filled f (yields v t) []       ()
filled f (yields v t) (x ∷ xs) h  = let e , is , as = filled f t xs (snd (behind h)) in yields x e , one-more-answer (sym (fst (behind h))) is , cong (x ∷_) as

-- The beginning of a list of projections is one of the list.
beginning : (f : B → A) (ys : List B) (zs : List A) {more : List A} → map f ys ≡ zs ++ more → Σ (List B) λ xs → Σ (List B) λ more′ → (zs ≡ map f xs) × (ys ≡ xs ++ more′)
beginning f ys       []       e  = [] , ys , refl , refl
beginning f []       (z ∷ zs) ()
beginning f (y ∷ ys) (z ∷ zs) e  = let xs , more , is , as = beginning f ys zs (snd (behind e)) in (y ∷ xs) , more , joined (sym (fst (behind e))) is , cong (y ∷_) as

map-twice : (g : B → C) (f : A → B) (t : Trace A) → map-notes g (map-notes f t) ≡ map-notes (λ x → g (f x)) t
map-twice g f ended        = refl
map-twice g f going        = refl
map-twice g f (silent t)   = cong silent (map-twice g f t)
map-twice g f (yields v t) = cong (yields (g (f v))) (map-twice g f t)

-- A projection that keeps answers apart keeps notes apart.
notes-once : (f : A → B) → ((x y : A) → f x ≡ f y → x ≡ y) → (t u : Trace A) → map-notes f t ≡ map-notes f u → t ≡ u
notes-once f h ended        ended        e  = refl
notes-once f h going        going        e  = refl
notes-once f h (silent t)   (silent u)   e  = cong silent (notes-once f h t u (cong (λ { (silent t) → t ; t → t }) e))
notes-once f h (yields v t) (yields w u) e  = one-more-answer (h v w (cong (λ { (yields v _) → v ; _ → f v }) e)) (notes-once f h t u (cong (λ { (yields _ t) → t ; t → t }) e))
notes-once f h ended        going        ()
notes-once f h ended        (silent _)   ()
notes-once f h ended        (yields _ _) ()
notes-once f h going        ended        ()
notes-once f h going        (silent _)   ()
notes-once f h going        (yields _ _) ()
notes-once f h (silent _)   ended        ()
notes-once f h (silent _)   going        ()
notes-once f h (silent _)   (yields _ _) ()
notes-once f h (yields _ _) ended        ()
notes-once f h (yields _ _) going        ()
notes-once f h (yields _ _) (silent _)   ()

------------------------------------------------------------------------
-- CA23C's mapped session is that of CA24D.Pages

private
  mapᵀ-is : (g : A → B) (t : Tree A) → mapᵀ g t ≡ change g t
  mapᵀ-is g (ret v)        = refl
  mapᵀ-is g (choice i l r) = both-sides (mapᵀ-is g l) (mapᵀ-is g r)
    where
    both-sides : {l l′ r r′ : Tree _} → l ≡ l′ → r ≡ r′ → choice i l r ≡ choice i l′ r′
    both-sides refl refl = refl
  mapᵀ-is g fail           = refl

  sides-is : (g : A → B) (δ : Decisions) (i : ID) (l r : Tree A) → _≡_ {A = Waiting B} (waits δ i (mapᵀ g l) (mapᵀ g r)) (waits δ i (change g l) (change g r))
  sides-is g δ i l r = trans (cong (λ l → waits δ i l (mapᵀ g r)) (mapᵀ-is g l)) (cong (waits δ i (change g l)) (mapᵀ-is g r))

  pending-is : (g : A → B) (ps : List (Item A)) (ws : List (Waiting A)) → Session.pending (mapped-session g (session ps ws)) ≡ map (itemᶠ g) ps
  pending-is g []               ws = refl
  pending-is g (item n δ t ∷ k) ws = joined (cong (item n δ) (mapᵀ-is g t)) (pending-is g k ws)

  waiting-is : (g : A → B) (ps : List (Item A)) (ws : List (Waiting A)) → Session.waiting (mapped-session g (session ps ws)) ≡ map (waitingᶠ g) ws
  waiting-is g ps []                   = refl
  waiting-is g ps (waits δ i l r ∷ ws) = joined (sides-is g δ i l r) (waiting-is g ps ws)

  mapped-is : (g : A → B) (x : Session A) → mapped-session g x ≡ changed g x
  mapped-is g (session ps ws) = both-parts (pending-is g ps ws) (waiting-is g ps ws)
    where
    both-parts : {ps ps′ : List (Item _)} {ws ws′ : List (Waiting _)} → ps ≡ ps′ → ws ≡ ws′ → session ps ws ≡ session ps′ ws′
    both-parts refl refl = refl

-- Erasure of the notes, after any requests.
erased-notes : (first : Nat) (t : Tree A) (rs : List Request) (q : Nat)
             → map-notes snd (trace q (snd (serve rs (by-rounds first (labelled [] t))))) ≡ trace q (snd (serve rs (by-rounds first t)))
erased-notes first t rs q = trans (sym (notes-map snd q (snd (serve rs x)))) (cong (trace q)
  (trans (mapped-is snd (snd (serve rs x))) (trans (sym (cong snd (serve-changed snd rs x))) (cong (λ t → snd (serve rs (by-rounds first t))) (erased-tree [] t)))))
  where x = by-rounds first (labelled [] t)

------------------------------------------------------------------------
-- The evidence

record Evidence-notes (p : Linked) (first : Nat) (rs : List Request) (q : Nat) : Set where
  field
    noted-evidence : Trace (Origin p)
    -- Projected to paths with values, the notes of the labelled search. To values, those of the plain one.
    as-labelled : map-notes (label p) noted-evidence ≡ trace q (snd (serve rs (by-rounds first (labelled [] (shape p)))))
    as-plain    : map-notes fst noted-evidence ≡ trace q (snd (serve rs (by-rounds first (shape p))))
    -- Their answers go on in the source evidence where the requests ended.
    later       : List (Origin p)
    stretch     : drop (length (fst (serve rs (by-rounds first (shape p))))) (origins p first) ≡ answers-in noted-evidence ++ later
open Evidence-notes public

evidence : (p : Linked) (first : Nat) (rs : List Request) (q : Nat) → Evidence-notes p first rs q
evidence p first rs q = record
  { noted-evidence = e
  ; as-labelled    = is
  ; as-plain       = trans (sym (map-twice snd (label p) e)) (trans (cong (map-notes snd) is) (erased-notes first (shape p) rs q))
  ; later          = fst (snd cut-off)
  ; stretch        = trans (snd (snd (snd cut-off))) (cong (_++ fst (snd cut-off)) (sym as)) }
  where
  x = by-rounds first (labelled [] (shape p))
  y = snd (serve rs x)
  given-before = fst (serve rs x)

  as-many : length given-before ≡ length (fst (serve rs (by-rounds first (shape p))))
  as-many = trans (sym (length-map snd given-before)) (trans (cong (λ m → length (fst m)) (sym (serve-changed snd rs x))) (cong (λ t → length (fst (serve rs (by-rounds first t)))) (erased-tree [] (shape p))))

  -- What the requests and then q transitions give is a beginning of the projected evidence.
  T = spent rs x
  both-given : fst (stepped (T + q) x) ≡ given-before ++ fst (stepped q y)
  both-given = trans (cong fst (stepped-+ T q x)) (cong (λ m → fst m ++ fst (stepped q (snd m))) (sym (serve-is rs x)))

  prefix : Σ (List _) λ more → map (label p) (origins p first) ≡ given-before ++ (fst (stepped q y) ++ more)
  prefix = after-all , trans (sym (projected p first)) (trans (snd got) (trans (cong (_++ after-all) (trans (alone (CA11J.Rounds.more one x)) (trans (cong fst (in-one (T + q) x)) both-given))) (++-assoc given-before (fst (stepped q y)) after-all)))
    where
    one = suc (length (fst (stepped (T + q) x))) answers-within (T + q)
    got = served-prefix first (labelled [] (shape p)) (one ∷ [])
    after-all = fst got
    alone : (m : List _ × Session _) → fst (serve-on [] m) ≡ fst m
    alone (vs , _) = ++-[] vs

  rest-is : map (label p) (drop (length (fst (serve rs (by-rounds first (shape p))))) (origins p first)) ≡ fst (stepped q y) ++ fst prefix
  rest-is = trans (sym (drop-map (label p) (length (fst (serve rs (by-rounds first (shape p))))) (origins p first))) (trans (cong (λ n → drop n (map (label p) (origins p first))) (sym as-many))
    (trans (cong (drop (length given-before)) (snd prefix)) (drop-++ given-before _)))

  cut-off = beginning (label p) _ (fst (stepped q y)) rest-is
  put-back = filled (label p) (trace q y) (fst cut-off) (trans (answers-are q y) (fst (snd (snd cut-off))))
  e  = fst put-back
  is = fst (snd put-back)
  as = snd (snd put-back)

-- There are no others: the labelled notes determine the evidence.
evidence-once : (p : Linked) (first : Nat) (rs : List Request) (q : Nat) (e : Trace (Origin p))
              → map-notes (label p) e ≡ trace q (snd (serve rs (by-rounds first (labelled [] (shape p))))) → e ≡ noted-evidence (evidence p first rs q)
evidence-once p first rs q e h = notes-once (label p) (label-once p) e _ (trans h (sym (as-labelled (evidence p first rs q))))
