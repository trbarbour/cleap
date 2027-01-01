{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA37M, real searches and their places.
--
--   `Follows`   what a client saw: the search wasn't over before each of these transitions, and the transition
--               gave an answer or not;
--   `to-run`    then the places of the search take that run;
--   `made`      and for each run to the end there is a tree whose search takes it. It is made from the end
--               backwards, with `CA36M.Same.back`: any trees may be in the places that are left.
module CA37M.Searches where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (Tree ; ret ; choice ; fail ; ID ; Decisions ; sameID ; decided ; cut ; exhausted ; _≤_ ; ≤-refl ; ≤-suc)
open import Link.States using (decided-here)
open import CA11F.Machine using (Item ; item ; length)
open import CA11J.Rounds using (Session ; session ; by-rounds ; resumed ; state-of)
open import CA14G.Machine using (Waiting ; waits ; module Keep)
open import CA19J.Runs using (stepped ; stepped-+)
open import CA20J.Remaining using (Ends ; Ends-once) renaming (ends to its-end)
open import CA35M.Traces using (Trace ; some ; recorded)
open import CA36M.Same using (next ; Same-places ; Same-items ; Same-waiting ; back ; fewer-left ; record-one)
open import CA37M.Places
open import CA37M.Runs
open Keep using (opened)

private variable
  A : Set

------------------------------------------------------------------------
-- The places of a search

limits-of : List (Item A) → List Nat
limits-of []               = []
limits-of (item n _ _ ∷ p) = n ∷ limits-of p

places-of : Session A → Places
places-of (session p w) = places (limits-of p) (length w)

-- After n transitions
behind : Nat → Session A → Session A
behind zero    s = s
behind (suc n) s = behind n (next s)

behind-is : (n : Nat) (s : Session A) → snd (stepped n s) ≡ behind n s
behind-is zero    s = refl
behind-is (suc n) s = trans (cong snd (stepped-+ 1 n s)) (behind-is n (next s))

Follows : Session A → Trace → Set
Follows s []       = ⊤
Follows s (b ∷ bs) = (state-of s ≡ cut) × ((some (fst (stepped 1 s)) ≡ b) × Follows (next s) bs)

-- It is what CA35M records.
recorded-is : (bs : Trace) (s : Session A) → Follows s bs → recorded (length bs) s ≡ bs
recorded-is []       s f             = refl
recorded-is (b ∷ bs) s (c , (e , f)) = trans (record-one (length bs) s c) (trans (cong (_∷ recorded (length bs) (next s)) e) (cong (b ∷_) (recorded-is bs (next s) f)))

follows-++ : (bs cs : Trace) (s : Session A) → Follows s (bs ++ cs) → Follows s bs × Follows (behind (length bs) s) cs
follows-++ []       cs s f             = tt , f
follows-++ (b ∷ bs) cs s (c , (e , f)) = (c , (e , fst (follows-++ bs cs (next s) f))) , snd (follows-++ bs cs (next s) f)

ends-behind : (n r : Nat) (s : Session A) → Ends (n + r) (resumed s) → Ends r (resumed (behind n s))
ends-behind zero    r s e = e
ends-behind (suc n) r s e = ends-behind n r (next s) (fewer-left 1 (n + r) s e)

------------------------------------------------------------------------
-- From searches to runs

private
  limits-opened : (g : Nat) (w : List (Waiting A)) (p : List (Item A)) → g ≡ 0 → limits-of (opened g w p) ≡ opening (length w) (limits-of p)
  limits-opened g []                  p e    = refl
  limits-opened .0 (waits δ i l r ∷ w) p refl = limits-opened 0 w (item 0 ((i , false) ∷ δ) l ∷ item 0 ((i , true) ∷ δ) r ∷ p) refl

one-step : (s : Session A) → state-of s ≡ cut → places-of (next s) ∈ moves (places-of s) (some (fst (stepped 1 s)))
one-step (session [] []) ()
one-step (session [] (waits δ i l r ∷ w)) c = inl (cong (λ ns → places ns zero) (sym (limits-opened 0 w (item 0 ((i , false) ∷ δ) l ∷ item 0 ((i , true) ∷ δ) r ∷ []) refl)))
one-step (session (item zero    δ (ret v) ∷ p) w)        c = inl refl
one-step (session (item (suc n) δ (ret v) ∷ p) w)        c = inl refl
one-step (session (item zero    δ fail ∷ p) w)           c = inl refl
one-step (session (item (suc n) δ fail ∷ p) w)           c = inl refl
one-step (session (item zero    δ (choice i l r) ∷ p) w) c with decided i δ
... | just false = inr (inl refl)
... | just true  = inr (inl refl)
... | nothing    = inr (inr (inl refl))
one-step (session (item (suc n) δ (choice i l r) ∷ p) w) c with decided i δ
... | just false = inr (inl refl)
... | just true  = inr (inl refl)
... | nothing    = inr (inr (inl refl))

first-step : (first : Nat) (t : Tree A) → places-of (next (by-rounds first t)) ∈ first-moves first (some (fst (stepped 1 (by-rounds first t))))
first-step zero    (ret v)        = inl refl
first-step (suc n) (ret v)        = inl refl
first-step zero    fail           = inl refl
first-step (suc n) fail           = inl refl
first-step zero    (choice i l r) = inr (inl refl)
first-step (suc n) (choice i l r) = inr (inl refl)

to-run : (bs : Trace) (s : Session A) → Follows s bs → Run (places-of s) bs (places-of (behind (length bs) s))
to-run []       s f             = refl
to-run (b ∷ bs) s (c , (e , f)) = places-of (next s) , (subst (λ b → places-of (next s) ∈ moves (places-of s) b) e (one-step s c) , to-run bs (next s) f)

private
  over-is : (s : Session A) → state-of s ≡ exhausted → at-least (places-of s) ≡ 0
  over-is (session [] []) e = refl
  over-is (session [] (_ ∷ _)) ()
  over-is (session (_ ∷ _) _)  ()

  over-closes : (k : Nat) → k ≡ 0 → Closes k 0
  over-closes .0 refl = tt

to-close : (r : Nat) (s : Session A) → Ends r (resumed s) → Closes (at-least (places-of s)) r
to-close zero    s e       = over-closes (at-least (places-of s)) (over-is s e)
to-close (suc r) s (c , e) = closes-more (at-least (places-of s)) (at-least (places-of (next s))) r (fst needs) (snd needs) (to-close r (next s) (fewer-left 1 r s (c , e)))
  where needs = needs-one (places-of s) (places-of (next s)) (some (fst (stepped 1 s))) (one-step s c)

------------------------------------------------------------------------
-- From runs to searches

private
  items-trans : (p q r : List (Item A)) → Same-items p q → Same-items q r → Same-items p r
  items-trans []               []               []               e f = tt
  items-trans (item n δ _ ∷ p) (item _ _ _ ∷ q) (item _ _ _ ∷ r) (a , (b , e)) (c , (d , f)) = trans a c , (trans b d , items-trans p q r e f)
  items-trans []               (_ ∷ _) r       () f
  items-trans (_ ∷ _)          []      r       () f
  items-trans []               []      (_ ∷ _) e ()
  items-trans (_ ∷ _)          (item _ _ _ ∷ _) [] e ()

  waiting-trans : (v w u : List (Waiting A)) → Same-waiting v w → Same-waiting w u → Same-waiting v u
  waiting-trans []                  []                  []                  e f = tt
  waiting-trans (waits δ i _ _ ∷ v) (waits _ _ _ _ ∷ w) (waits _ _ _ _ ∷ u) (a , (b , e)) (c , (d , f)) = trans a c , (trans b d , waiting-trans v w u e f)
  waiting-trans []      (_ ∷ _) u       () f
  waiting-trans (_ ∷ _) []      u       () f
  waiting-trans []      []      (_ ∷ _) e ()
  waiting-trans (_ ∷ _) (waits _ _ _ _ ∷ _) [] e ()

  places-trans : (s t u : Session A) → Same-places s t → Same-places t u → Same-places s u
  places-trans (session p v) (session q w) (session r u) (a , b) (c , d) = items-trans p q r a c , waiting-trans v w u b d

  items-refl : (p : List (Item A)) → Same-items p p
  items-refl []               = tt
  items-refl (item n δ t ∷ p) = refl , (refl , items-refl p)

  waiting-refl : (w : List (Waiting A)) → Same-waiting w w
  waiting-refl []                  = tt
  waiting-refl (waits δ i l r ∷ w) = refl , (refl , waiting-refl w)

  same-front : (n : Nat) (δ : Decisions) (t t′ : Tree A) (p : List (Item A)) (w : List (Waiting A)) → Same-places (session (item n δ t ∷ p) w) (session (item n δ t′ ∷ p) w)
  same-front n δ t t′ p w = (refl , (refl , items-refl p)) , waiting-refl w

  -- A choice of this path is always there to be made again, and there is always a new one.
  name : Nat → ID
  name zero    = []
  name (suc k) = false ∷ name k

  other-name : (k m : Nat) → suc m ≤ k → sameID (name k) (name m) ≡ false
  other-name (suc k) zero    p = refl
  other-name (suc k) (suc m) p = other-name k m p

  Below : Nat → Decisions → Set
  Below k []            = ⊤
  Below k ((i , b) ∷ δ) = (Σ Nat λ m → (i ≡ name m) × (suc m ≤ k)) × Below k δ

  new : (k : Nat) (δ : Decisions) → Below k δ → decided (name k) δ ≡ nothing
  new k []            l                       = refl
  new k ((.(name m) , b) ∷ δ) ((m , (refl , p)) , l) with sameID (name k) (name m) | other-name k m p
  ... | false | e = new k δ l
  ... | true  | ()

  higher : (k : Nat) (δ : Decisions) → Below k δ → Below (suc k) δ
  higher k []            l                    = tt
  higher k ((i , b) ∷ δ) ((m , (e , p)) , l) = (m , (e , ≤-suc (suc m) k p)) , higher k δ l

  Ready : Decisions → Set
  Ready δ = (Σ Nat λ k → Below k δ) × (Σ ID λ i → Σ Bool λ b → decided i δ ≡ just b)

  one-more : (k : Nat) (δ : Decisions) (b : Bool) → Below k δ → Ready ((name k , b) ∷ δ)
  one-more k δ b l = (suc k , ((k , (refl , ≤-refl k)) , higher k δ l)) , (name k , (b , decided-here (name k) b δ))

  Ready-items : List (Item A) → Set
  Ready-items []               = ⊤
  Ready-items (item n δ t ∷ p) = Ready δ × Ready-items p

  Ready-waiting : List (Waiting A) → Set
  Ready-waiting []                  = ⊤
  Ready-waiting (waits δ i l r ∷ w) = (Ready ((i , false) ∷ δ) × Ready ((i , true) ∷ δ)) × Ready-waiting w

  Ready-all : Session A → Set
  Ready-all (session p w) = Ready-items p × Ready-waiting w

  ready-opened : (w : List (Waiting A)) (p : List (Item A)) → Ready-waiting w → Ready-items p → Ready-items (opened 0 w p)
  ready-opened []                  p a             b = b
  ready-opened (waits δ i l r ∷ w) p ((c , d) , a) b = ready-opened w _ a (c , (d , b))

  -- With other trees in its places the search makes that move.
  Moved : A → Session A → Bool → Places → Set
  Moved a s b P = Σ (Session _) λ s′ → Same-places s s′ × ((state-of s′ ≡ cut) × ((some (fst (stepped 1 s′)) ≡ b) × ((places-of (next s′) ≡ P) × Ready-all (next s′))))

module _ (a : A) where

  private
    -- What a choice at the front does
    chosen-again : (n : Nat) (δ : Decisions) (p : List (Item A)) (w : List (Waiting A)) → Ready-all (session (item n δ fail ∷ p) w)
                 → Moved a (session (item n δ fail ∷ p) w) false (places (n ∷ limits-of p) (length w))
    chosen-again n δ p w ((q@(_ , (i , (b , e))) , r) , u) = s′ , (same-front n δ fail (choice i fail fail) p w , (refl , by b e))
      where
      s′ = session (item n δ (choice i fail fail) ∷ p) w
      by : (b : Bool) → decided i δ ≡ just b → (some (fst (stepped 1 s′)) ≡ false) × ((places-of (next s′) ≡ places (n ∷ limits-of p) (length w)) × Ready-all (next s′))
      by b e with decided i δ
      by b     () | nothing
      by b     e  | just false = refl , (refl , ((q , r) , u))
      by b     e  | just true  = refl , (refl , ((q , r) , u))

    chosen-anew : (n : Nat) (δ : Decisions) (p : List (Item A)) (w : List (Waiting A)) → Ready-all (session (item (suc n) δ fail ∷ p) w)
                → Moved a (session (item (suc n) δ fail ∷ p) w) false (places (n ∷ n ∷ limits-of p) (length w))
    chosen-anew n δ p w ((((k , l) , _) , r) , u) = s′ , (same-front (suc n) δ fail (choice (name k) fail fail) p w , (refl , by (new k δ l)))
      where
      s′ = session (item (suc n) δ (choice (name k) fail fail) ∷ p) w
      by : decided (name k) δ ≡ nothing → (some (fst (stepped 1 s′)) ≡ false) × ((places-of (next s′) ≡ places (n ∷ n ∷ limits-of p) (length w)) × Ready-all (next s′))
      by e with decided (name k) δ
      by e  | nothing = refl , (refl , ((one-more k δ false l , (one-more k δ true l , r)) , u))
      by () | just _

    has-to-wait : (δ : Decisions) (p : List (Item A)) (w : List (Waiting A)) → Ready-all (session (item zero δ fail ∷ p) w)
                → Moved a (session (item zero δ fail ∷ p) w) false (places (limits-of p) (suc (length w)))
    has-to-wait δ p w ((((k , l) , _) , r) , u) = s′ , (same-front zero δ fail (choice (name k) fail fail) p w , (refl , by (new k δ l)))
      where
      s′ = session (item zero δ (choice (name k) fail fail) ∷ p) w
      by : decided (name k) δ ≡ nothing → (some (fst (stepped 1 s′)) ≡ false) × ((places-of (next s′) ≡ places (limits-of p) (suc (length w))) × Ready-all (next s′))
      by e with decided (name k) δ
      by e  | nothing = refl , (refl , (r , ((one-more k δ false l , one-more k δ true l) , u)))
      by () | just _

    failed : (n : Nat) (δ : Decisions) (p : List (Item A)) (w : List (Waiting A)) → Ready-all (session (item n δ fail ∷ p) w)
           → Moved a (session (item n δ fail ∷ p) w) false (places (limits-of p) (length w))
    failed n δ p w ((q , r) , u) = session (item n δ fail ∷ p) w , (same-front n δ fail fail p w , (refl , (refl , (refl , (r , u)))))

    -- Whatever tree is there now
    instead : (n : Nat) (δ : Decisions) (t : Tree A) (p : List (Item A)) (w : List (Waiting A)) {b : Bool} {P Q : Places}
            → Moved a (session (item n δ fail ∷ p) w) b P → P ≡ Q → Moved a (session (item n δ t ∷ p) w) b Q
    instead n δ t p w (s′ , (e , (c , (o , (i , y))))) j = s′ , (places-trans (session (item n δ t ∷ p) w) (session (item n δ fail ∷ p) w) s′ (same-front n δ t fail p w) e , (c , (o , (trans i j , y))))

  can-move : (s : Session A) (b : Bool) (P : Places) → Ready-all s → P ∈ moves (places-of s) b → Moved a s b P
  can-move (session [] [])                           b     P y ()
  can-move (session [] (_ ∷ _))                      true  P y ()
  can-move (session [] w@(waits δ i l r ∷ v))        false P y@(_ , u) (inl e) = session [] w , ((tt , waiting-refl w) , (refl , (refl , (is , (ready-opened w [] u tt , tt)))))
    where
    is : places (limits-of (opened 0 w [])) zero ≡ P
    is = trans (cong (λ ns → places ns zero) (limits-opened 0 w [] refl)) e
  can-move (session [] (waits _ _ _ _ ∷ _))          false P y (inr ())
  can-move (session (item n δ t ∷ p) w)              true  P ((q , r) , u) (inl e) = session (item n δ (ret a) ∷ p) w , (same-front n δ t (ret a) p w , (refl , (refl , (e , (r , u)))))
  can-move (session (item n δ t ∷ p) w)              true  P y (inr ())
  can-move (session (item zero δ t ∷ p) w)           false P y (inl e)             = instead zero δ t p w (failed zero δ p w y) e
  can-move (session (item zero δ t ∷ p) w)           false P y (inr (inl e))       = instead zero δ t p w (chosen-again zero δ p w y) e
  can-move (session (item zero δ t ∷ p) w)           false P y (inr (inr (inl e))) = instead zero δ t p w (has-to-wait δ p w y) e
  can-move (session (item zero δ t ∷ p) w)           false P y (inr (inr (inr ())))
  can-move (session (item (suc n) δ t ∷ p) w)        false P y (inl e)             = instead (suc n) δ t p w (failed (suc n) δ p w y) e
  can-move (session (item (suc n) δ t ∷ p) w)        false P y (inr (inl e))       = instead (suc n) δ t p w (chosen-again (suc n) δ p w y) e
  can-move (session (item (suc n) δ t ∷ p) w)        false P y (inr (inr (inl e))) = instead (suc n) δ t p w (chosen-anew n δ p w y) e
  can-move (session (item (suc n) δ t ∷ p) w)        false P y (inr (inr (inr ())))

  private
    over : (s : Session A) → places-of s ≡ none-left → state-of s ≡ exhausted
    over (session [] []) e = refl
    over (session [] (_ ∷ _)) ()
    over (session (_ ∷ _) _)  ()

    ends-later : (n : Nat) (s : Session A) → state-of s ≡ cut → Ends n (resumed (next s)) → Ends (suc n) (resumed s)
    ends-later n s c e = by (its-end (resumed s))
      where
      by : (Σ Nat λ m → Ends m (resumed s)) → Ends (suc n) (resumed s)
      by (zero , o)  = ⊥-elim (not-both (trans (sym o) c))
        where
        not-both : exhausted ≡ cut → ⊥
        not-both ()
      by (suc m , o) = subst (λ m → Ends (suc m) (resumed s)) (Ends-once m n (resumed (next s)) (fewer-left 1 m s o) e) o

    -- One move, and what comes after it
    joined : (b : Bool) (bs : Trace) (s s⁺ : Session A) → Same-places s s⁺ → state-of s⁺ ≡ cut → some (fst (stepped 1 s⁺)) ≡ b
           → (Σ (Session A) λ σ → Same-places (next s⁺) σ × (Follows σ bs × Ends (length bs) (resumed σ)))
           → Σ (Session A) λ s′ → Same-places s s′ × (Follows s′ (b ∷ bs) × Ends (suc (length bs)) (resumed s′))
    joined b bs s s⁺ p c o (σ , (q , (f , E))) = by (back 1 s⁺ σ q)
      where
      by : _ → _
      by (s′ , (p′ , ((e , (v , _)) , i))) = s′ , (places-trans s s⁺ s′ p p′ , ((c′ , (trans (sym (cong some v)) o , subst (λ σ → Follows σ bs) (sym i) f)) , ends-later (length bs) s′ c′ (subst (λ σ → Ends (length bs) (resumed σ)) (sym i) E)))
        where
        c′ = trans (sym e) c

  made : (bs : Trace) (s : Session A) → Ready-all s → Run (places-of s) bs none-left
       → Σ (Session A) λ s′ → Same-places s s′ × (Follows s′ bs × Ends (length bs) (resumed s′))
  made []       s y e             = s , (self s , (tt , over s e))
    where
    self : (s : Session A) → Same-places s s
    self (session p w) = items-refl p , waiting-refl w
  made (b ∷ bs) s y (P , (m , r)) = by (can-move s b P y m)
    where
    by : Moved a s b P → _
    by (s⁺ , (p , (c , (o , (i , y′))))) = joined b bs s s⁺ p c o (made bs (next s⁺) y′ (subst (λ P → Run P bs none-left) (sym i) r))

  -- The same from the root, where no choice was made before
  made-first : (first : Nat) (b : Bool) (bs : Trace) (P : Places) → P ∈ first-moves first b → Run P bs none-left
             → Σ (Tree A) λ t → Follows (by-rounds first t) (b ∷ bs) × Ends (suc (length bs)) (resumed (by-rounds first t))
  made-first first b bs P m r = by first b m
    where
    a-tree : (first : Nat) (t : Tree A) (s : Session A) → Same-places (by-rounds first t) s → Σ (Tree A) λ t′ → s ≡ by-rounds first t′
    a-tree first t (session (item _ _ t′ ∷ []) [])     ((refl , (refl , _)) , _) = t′ , refl
    a-tree first t (session (item _ _ _ ∷ _ ∷ _) _)    ((_ , (_ , ())) , _)
    a-tree first t (session (item _ _ _ ∷ []) (_ ∷ _)) (_ , ())
    a-tree first t (session [] _)                      (() , _)
    from-tree : (first : Nat) (t : Tree A) (b : Bool) → some (fst (stepped 1 (by-rounds first t))) ≡ b → places-of (next (by-rounds first t)) ≡ P → Ready-all (next (by-rounds first t))
              → Σ (Tree A) λ t → Follows (by-rounds first t) (b ∷ bs) × Ends (suc (length bs)) (resumed (by-rounds first t))
    from-tree first t b o i y = by (joined b bs s s ((refl , (refl , tt)) , tt) refl o (made bs (next s) y (subst (λ P → Run P bs none-left) (sym i) r)))
      where
      s = by-rounds first t
      Good : Session A → Set
      Good s = Follows s (b ∷ bs) × Ends (suc (length bs)) (resumed s)
      by : (Σ (Session A) λ s′ → Same-places s s′ × Good s′) → Σ (Tree A) λ t → Good (by-rounds first t)
      by (s′ , (p , g)) = on (a-tree first t s′ p)
        where
        on : _ → Σ (Tree A) λ t → Good (by-rounds first t)
        on (t′ , e) = t′ , subst Good e g
    side : (b : Bool) → Ready (([] , b) ∷ [])
    side b = one-more 0 [] b tt
    by : (first : Nat) (b : Bool) → P ∈ first-moves first b → Σ (Tree A) λ t → Follows (by-rounds first t) (b ∷ bs) × Ends (suc (length bs)) (resumed (by-rounds first t))
    by zero    true  (inl e)       = from-tree zero (ret a) true refl e (tt , tt)
    by (suc n) true  (inl e)       = from-tree (suc n) (ret a) true refl e (tt , tt)
    by zero    false (inl e)       = from-tree zero fail false refl e (tt , tt)
    by (suc n) false (inl e)       = from-tree (suc n) fail false refl e (tt , tt)
    by zero    false (inr (inl e)) = from-tree zero (choice [] fail fail) false refl e (tt , ((side false , side true) , tt))
    by (suc n) false (inr (inl e)) = from-tree (suc n) (choice [] fail fail) false refl e ((side false , (side true , tt)) , tt)
    by zero    true  (inr ())
    by (suc n) true  (inr ())
    by zero    false (inr (inr ()))
    by (suc n) false (inr (inr ()))
