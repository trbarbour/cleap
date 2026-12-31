{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA36M, what a search has shown says nothing about the trees that are left.
--
--   `back`      take any session, and put other trees in the places that are left after n transitions. There is a
--               session that comes to just that, with the same replies on the way: the same answers and the
--               same status after each transition;
--   `quiet`     so there is one that has the same n transitions, ends where the first one does, and gives no
--               answer in between;
--   `long`      and if the search isn't over, one that gives no answer for as many transitions as one likes.
module CA36M.Same where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime hiding (some ; left ; right)
open import CA11F.Machine using (Item ; item ; length)
open import CA14G.Machine using (Waiting ; waits ; module Keep)
open import CA14G.Demand using (ticks)
open import CA11J.Rounds
open import CA19J.Runs using (stepped ; stepped-+ ; ticks-+ ; used-by ; more-is-stepped ; ≤-antisym)
open import CA20I.Counting using (Reply ; reply ; uncounted ; transitions ; more-counted)
open import CA20I.Exact using (same-reply ; same-count)
open import CA20J.Remaining using (Ends ; status-of ; ends ; over-by ; by-then ; Ends-after)
open import CA35M.Last using (silent)
open import CA35M.Traces using (some ; recorded ; recorded-on)
open Keep using (Search ; search′ ; state ; tick ; advanceC ; opened)

private variable
  A : Set

next : Session A → Session A
next s = snd (stepped 1 s)

------------------------------------------------------------------------
-- The same places, with any trees in them

Same-items : List (Item A) → List (Item A) → Set
Same-items []               []                  = ⊤
Same-items (item n δ _ ∷ p) (item n′ δ′ _ ∷ p′) = (n ≡ n′) × ((δ ≡ δ′) × Same-items p p′)
Same-items _                _                   = ⊥

Same-waiting : List (Waiting A) → List (Waiting A) → Set
Same-waiting []                  []                       = ⊤
Same-waiting (waits δ i _ _ ∷ w) (waits δ′ i′ _ _ ∷ w′) = (δ ≡ δ′) × ((i ≡ i′) × Same-waiting w w′)
Same-waiting _                   _                        = ⊥

Same-places : Session A → Session A → Set
Same-places (session p w) (session p′ w′) = Same-items p p′ × Same-waiting w w′

same-state : (s s′ : Session A) → Same-places s s′ → state-of s ≡ state-of s′
same-state (session [] [])                (session [] [])                 q        = refl
same-state (session [] (_ ∷ _))           (session [] (_ ∷ _))            q        = refl
same-state (session (item _ _ _ ∷ _) _)   (session (item _ _ _ ∷ _) _)    q        = refl
same-state (session [] [])                (session [] (_ ∷ _))            (_ , ())
same-state (session [] (waits _ _ _ _ ∷ _)) (session [] [])               (_ , ())
same-state (session [] _)                 (session (_ ∷ _) _)             (() , _)
same-state (session (item _ _ _ ∷ _) _)   (session [] _)                  (() , _)

-- The same replies to n requests of one transition each, and the same status before each of them
Same-replies : Nat → Session A → Session A → Set
Same-replies zero    s s′ = state-of s ≡ state-of s′
Same-replies (suc n) s s′ = (state-of s ≡ state-of s′) × ((fst (stepped 1 s) ≡ fst (stepped 1 s′)) × Same-replies n (next s) (next s′))

------------------------------------------------------------------------
-- One transition back

private
  Unopened : Nat → (w : List (Waiting A)) (k q : List (Item A)) → Set
  Unopened {A} g w k q = Σ (List (Waiting A)) λ w′ → Σ (List (Item A)) λ k′ → Same-waiting w w′ × (Same-items k k′ × (opened g w′ k′ ≡ q))

  unopened : (g : Nat) (w : List (Waiting A)) (k q : List (Item A)) → Same-items (opened g w k) q → Unopened g w k q
  unopened g []                  k q e = [] , (q , (tt , (e , refl)))
  unopened {A} g (waits δ i l r ∷ w) k q e = by (unopened g w (item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ k) q e)
    where
    by : Unopened g w (item g ((i , false) ∷ δ) l ∷ item g ((i , true) ∷ δ) r ∷ k) q → Unopened g (waits δ i l r ∷ w) k q
    by (w′ , (item _ _ l′ ∷ item _ _ r′ ∷ k′ , (f , ((refl , (refl , (refl , (refl , h)))) , o)))) = waits δ i l′ r′ ∷ w′ , (k′ , ((refl , (refl , f)) , (h , o)))
    by (w′ , ([] , (f , (() , o))))
    by (w′ , (item _ _ _ ∷ [] , (f , ((_ , (_ , ())) , o))))

  moved : Maybe Bool → Nat → Decisions → ID → Tree A → Tree A → List (Item A) → List (Waiting A) → List A × Session A
  moved d n δ i l r p w = paused (search′ 0 (advanceC d [] w n δ i l r p))

  unmoved : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A)) (w : List (Waiting A)) (σ : Session A) → Same-places (snd (moved d n δ i l r p w)) σ
          → Σ (Tree A × Tree A) λ (l′ , r′) → Σ (List (Item A) × List (Waiting A)) λ (p′ , w′) → (Same-items p p′ × Same-waiting w w′) × (moved d n δ i l′ r′ p′ w′ ≡ ([] , σ))
  unmoved (just false) n       δ i l r p w (session (item _ _ l′ ∷ p′) w′) ((refl , (refl , e)) , f) = (l′ , r) , ((p′ , w′) , ((e , f) , refl))
  unmoved (just false) n       δ i l r p w (session [] w′) (() , f)
  unmoved (just true)  n       δ i l r p w (session (item _ _ r′ ∷ p′) w′) ((refl , (refl , e)) , f) = (l , r′) , ((p′ , w′) , ((e , f) , refl))
  unmoved (just true)  n       δ i l r p w (session [] w′) (() , f)
  unmoved nothing      zero    δ i l r p w (session p′ (waits _ _ l′ r′ ∷ w′)) (e , (refl , (refl , f))) = (l′ , r′) , ((p′ , w′) , ((e , f) , refl))
  unmoved nothing      zero    δ i l r p w (session p′ []) (e , ())
  unmoved nothing      (suc n) δ i l r p w (session (item _ _ l′ ∷ item _ _ r′ ∷ p′) w′) ((refl , (refl , (refl , (refl , e)))) , f) = (l′ , r′) , ((p′ , w′) , ((e , f) , refl))
  unmoved nothing      (suc n) δ i l r p w (session [] w′) (() , f)
  unmoved nothing      (suc n) δ i l r p w (session (item _ _ _ ∷ []) w′) ((_ , (_ , ())) , f)

  no-answer : (d : Maybe Bool) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A)) (w : List (Waiting A)) → fst (moved d n δ i l r p w) ≡ []
  no-answer (just false) n       δ i l r p w = refl
  no-answer (just true)  n       δ i l r p w = refl
  no-answer nothing      zero    δ i l r p w = refl
  no-answer nothing      (suc n) δ i l r p w = refl

  one-back : (s σ : Session A) → Same-places (next s) σ → Σ (Session A) λ s′ → Same-places s s′ × (stepped 1 s′ ≡ (fst (stepped 1 s) , σ))
  one-back (session [] []) (session [] []) e = session [] [] , (e , refl)
  one-back (session [] []) (session [] (_ ∷ _)) (_ , ())
  one-back (session [] []) (session (_ ∷ _) _) (() , _)
  one-back (session [] w@(_ ∷ _)) (session q (_ ∷ _)) (_ , ())
  one-back (session [] w@(waits δ i l r ∷ v)) (session q []) (e , _) = by (unopened 0 w [] q e)
    where
    by : Unopened 0 w [] q → Σ (Session _) λ s′ → Same-places (session [] w) s′ × (stepped 1 s′ ≡ ([] , session q []))
    by ((waits δ i l r ∷ w′) , ([] , (f , (_ , refl)))) = session [] (waits δ i l r ∷ w′) , ((tt , f) , refl)
    by (_ , ((_ ∷ _) , (f , (() , _))))
    by ([] , ([] , (() , _)))
  one-back (session (item n δ (ret v) ∷ p) w) (session p′ w′) (e , f) = session (item n δ (ret v) ∷ p′) w′ , (((refl , (refl , e)) , f) , refl)
  one-back (session (item n δ fail ∷ p) w)    (session p′ w′) (e , f) = session (item n δ fail ∷ p′) w′ , (((refl , (refl , e)) , f) , refl)
  one-back (session (item n δ (choice i l r) ∷ p) w) σ e = by (unmoved (decided i δ) n δ i l r p w σ e)
    where
    by : _ → _
    by ((l′ , r′) , ((p′ , w′) , ((e , f) , g))) = session (item n δ (choice i l′ r′) ∷ p′) w′ , (((refl , (refl , e)) , f) , trans g (cong (_, σ) (sym (no-answer (decided i δ) n δ i l r p w))))

back : (n : Nat) (s σ : Session A) → Same-places (snd (stepped n s)) σ
     → Σ (Session A) λ s′ → Same-places s s′ × (Same-replies n s s′ × (snd (stepped n s′) ≡ σ))
back zero    s σ e = σ , (e , (same-state s σ e , refl))
back (suc n) s σ e = by (back n (next s) σ (subst (λ a → Same-places (snd a) σ) (stepped-+ 1 n s) e))
  where
  by : _ → _
  by (s₁ , (p , (r , q))) = on (one-back s s₁ p)
    where
    on : _ → _
    on (s′ , (p′ , o)) = s′ , (p′ , ((same-state s s′ p′ , (sym (cong fst o) , subst (Same-replies n (next s)) (sym (cong snd o)) r)) ,
                         trans (cong snd (stepped-+ 1 n s′)) (trans (cong (λ s → snd (stepped n s)) (cong snd o)) q)))

------------------------------------------------------------------------
-- What is recorded, transition by transition

private
  no-more : (s : Session A) → state-of s ≡ exhausted → stepped 1 s ≡ ([] , s)
  no-more (session [] []) e = refl
  no-more (session [] (_ ∷ _)) ()
  no-more (session (_ ∷ _) _)  ()

  -- One transition is made, if the search isn't over.
  one-made : (s : Session A) → state-of s ≡ cut → used-by (1 answers-within 1) s ≡ 1
  one-made (session [] []) ()
  one-made (session [] (_ ∷ _))                    e = refl
  one-made (session (item _ _ (ret _) ∷ _) _)      e = refl
  one-made (session (item _ _ fail ∷ _) _)         e = refl
  one-made (session (item _ _ (choice _ _ _) ∷ _) _) e = refl

  none-made : (s : Session A) → state-of s ≡ exhausted → used-by (1 answers-within 1) s ≡ 0
  none-made (session [] []) e = refl
  none-made (session [] (_ ∷ _)) ()
  none-made (session (_ ∷ _) _)  ()

  counted : (m n : Nat) (s : Session A) → used-by (1 answers-within 1) s ≡ n → recorded (suc m) s ≡ recorded-on m (reply (fst (stepped n s)) (snd (stepped n s)) n)
  counted m n s e = cong (recorded-on m) (by (more-counted (1 answers-within 1) s) (trans (same-reply (1 answers-within 1) s) (trans (more-is-stepped (1 answers-within 1) s) (cong (λ n → stepped n s) e))) (trans (same-count (1 answers-within 1) s) e))
    where
    by : (a : Reply _) {b : List _ × Session _} {n : Nat} → uncounted a ≡ b → transitions a ≡ n → a ≡ reply (fst b) (snd b) n
    by (reply vs s n) refl refl = refl

record-over : (m : Nat) (s : Session A) → state-of s ≡ exhausted → recorded m s ≡ []
record-over zero    s e = refl
record-over (suc m) s e = counted m 0 s (none-made s e)

record-one : (m : Nat) (s : Session A) → state-of s ≡ cut → recorded (suc m) s ≡ some (fst (stepped 1 s)) ∷ recorded m (next s)
record-one m s e = counted m 1 s (one-made s e)

private
  over-or-not : (s : Session A) → (state-of s ≡ exhausted) ⊎ (state-of s ≡ cut)
  over-or-not s = by (state-of s) refl
    where
    by : (q : Status) → state-of s ≡ q → (state-of s ≡ exhausted) ⊎ (state-of s ≡ cut)
    by exhausted e = inl e
    by cut       e = inr e

  stays : (n : Nat) (s : Session A) → state-of s ≡ exhausted → stepped n s ≡ ([] , s)
  stays zero    s e = refl
  stays (suc n) s e = trans (stepped-+ 1 n s) (by (stepped 1 s) (no-more s e))
    where
    by : (a : List _ × Session _) → a ≡ ([] , s) → ((fst a ++ fst (stepped n (snd a))) , snd (stepped n (snd a))) ≡ ([] , s)
    by .([] , s) refl = stays n s e

recorded-+ : (j m : Nat) (s : Session A) → recorded (j + m) s ≡ recorded j s ++ recorded m (snd (stepped j s))
recorded-+ zero    m s = refl
recorded-+ (suc j) m s = by (over-or-not s)
  where
  by : _ → _
  by (inl e) = trans (record-over (suc (j + m)) s e) (sym (trans (cong (_++ recorded m (snd (stepped (suc j) s))) (record-over (suc j) s e))
    (trans (cong (λ a → recorded m (snd a)) (stays (suc j) s e)) (record-over m s e))))
  by (inr e) = trans (record-one (j + m) s e) (trans (cong (some (fst (stepped 1 s)) ∷_) (recorded-+ j m (next s)))
    (sym (trans (cong (_++ recorded m (snd (stepped (suc j) s))) (record-one j s e)) (cong (λ a → (some (fst (stepped 1 s)) ∷ recorded j (next s)) ++ recorded m (snd a)) (stepped-+ 1 j s)))))

same-record : (n : Nat) (s s′ : Session A) → Same-replies n s s′ → recorded n s ≡ recorded n s′
same-record zero    s s′ e = refl
same-record (suc n) s s′ (e , (a , r)) = by (over-or-not s)
  where
  by : _ → _
  by (inl o) = trans (record-over (suc n) s o) (sym (record-over (suc n) s′ (trans (sym e) o)))
  by (inr c) = trans (record-one n s c) (trans (cong (λ vs → some vs ∷ recorded n (next s)) a) (trans (cong (some (fst (stepped 1 s′)) ∷_) (same-record n (next s) (next s′) r)) (sym (record-one n s′ (trans (sym e) c)))))

------------------------------------------------------------------------
-- The end

private
  exactly : (n n′ : Nat) (s s′ : Search A) → Ends n s → Ends n′ s′ → ((m : Nat) → status-of (ticks by-one m s) ≡ status-of (ticks by-one m s′)) → n ≡ n′
  exactly n n′ s s′ e e′ same = ≤-antisym n n′ (by-then n n′ s e (trans (same n′) (over-by n′ n′ s′ e′ (≤-refl n′)))) (by-then n′ n s′ e′ (trans (sym (same n)) (over-by n n s e (≤-refl n))))

-- After T transitions T fewer are left.
fewer-left : (T n : Nat) (s : Session A) → Ends (T + n) (resumed s) → Ends n (resumed (snd (stepped T s)))
fewer-left T n s e = by (ends (resumed (snd (stepped T s))))
  where
  by : (Σ Nat λ m → Ends m (resumed (snd (stepped T s)))) → Ends n (resumed (snd (stepped T s)))
  by (m , f) = subst (λ m → Ends m (resumed (snd (stepped T s)))) (sym (exactly n m (ticks by-one T (resumed s)) (resumed (snd (stepped T s))) (Ends-after T n (resumed s) e) f
    (λ q → trans (cong status-of (sym (ticks-+ T q (resumed s)))) (cong (λ a → state-of (snd a)) (stepped-+ T q s))))) f

-- All transitions are recorded, if there is room for them.
whole-record : (n m : Nat) (s : Session A) → Ends n (resumed s) → n ≤ m → length (recorded m s) ≡ n
whole-record zero    m       s e       p = cong length (record-over m s e)
whole-record (suc n) (suc m) s (c , e) p = trans (cong length (record-one m s c)) (cong suc (whole-record n m (next s) (fewer-left 1 n s (c , e)) p))

-- The same end, if it is so after n transitions
same-end : (n N : Nat) (s s′ : Session A) → Same-replies n s s′ → ((m : Nat) → state-of (snd (stepped m (snd (stepped n s)))) ≡ state-of (snd (stepped m (snd (stepped n s′)))))
         → Ends N (resumed s) → Ends N (resumed s′)
same-end n N s s′ r later e = by (ends (resumed s′))
  where
  always : (n : Nat) (s s′ : Session _) → Same-replies n s s′ → ((m : Nat) → state-of (snd (stepped m (snd (stepped n s)))) ≡ state-of (snd (stepped m (snd (stepped n s′)))))
         → (m : Nat) → state-of (snd (stepped m s)) ≡ state-of (snd (stepped m s′))
  always zero    s s′ r             later m       = later m
  always (suc n) s s′ (e , _)       later zero    = e
  always (suc n) s s′ (_ , (_ , r)) later (suc m) = trans (cong (λ a → state-of (snd a)) (stepped-+ 1 m s)) (trans (always n (next s) (next s′) r shifted m) (sym (cong (λ a → state-of (snd a)) (stepped-+ 1 m s′))))
    where
    shifted : (m : Nat) → state-of (snd (stepped m (snd (stepped n (next s))))) ≡ state-of (snd (stepped m (snd (stepped n (next s′)))))
    shifted m = trans (cong (λ a → state-of (snd (stepped m (snd a)))) (sym (stepped-+ 1 n s))) (trans (later m) (cong (λ a → state-of (snd (stepped m (snd a)))) (stepped-+ 1 n s′)))
  by : (Σ Nat λ m → Ends m (resumed s′)) → Ends N (resumed s′)
  by (m , f) = subst (λ m → Ends m (resumed s′)) (sym (exactly N m (resumed s) (resumed s′) e f (always n s s′ r later))) f

------------------------------------------------------------------------
-- Without any further answer

private
  hush : Tree A → Tree A
  hush (ret _)        = fail
  hush fail           = fail
  hush (choice i l r) = choice i (hush l) (hush r)

  hushed-items : List (Item A) → List (Item A)
  hushed-items []               = []
  hushed-items (item n δ t ∷ p) = item n δ (hush t) ∷ hushed-items p

  hushed-waiting : List (Waiting A) → List (Waiting A)
  hushed-waiting []                  = []
  hushed-waiting (waits δ i l r ∷ w) = waits δ i (hush l) (hush r) ∷ hushed-waiting w

  hushed : Session A → Session A
  hushed (session p w) = session (hushed-items p) (hushed-waiting w)

  hushed-same : (s : Session A) → Same-places s (hushed s)
  hushed-same (session p w) = items p , waiting w
    where
    items : (p : List (Item _)) → Same-items p (hushed-items p)
    items []               = tt
    items (item n δ t ∷ p) = refl , (refl , items p)
    waiting : (w : List (Waiting _)) → Same-waiting w (hushed-waiting w)
    waiting []                  = tt
    waiting (waits δ i l r ∷ w) = refl , (refl , waiting w)

  hushed-opened : (g : Nat) (w : List (Waiting A)) (k : List (Item A)) → opened g (hushed-waiting w) (hushed-items k) ≡ hushed-items (opened g w k)
  hushed-opened g []                  k = refl
  hushed-opened g (waits δ i l r ∷ w) k = hushed-opened g w _

  hushed-step : (s : Session A) → stepped 1 (hushed s) ≡ ([] , hushed (next s))
  hushed-step (session [] [])                       = refl
  hushed-step (session [] (waits δ i l r ∷ w))      = cong (λ p → [] , session p []) (hushed-opened 0 w _)
  hushed-step (session (item n δ (ret v) ∷ p) w)    = refl
  hushed-step (session (item n δ fail ∷ p) w)       = refl
  hushed-step (session (item n δ (choice i l r) ∷ p) w) = by (decided i δ) n
    where
    by : (d : Maybe Bool) (n : Nat) → moved d n δ i (hush l) (hush r) (hushed-items p) (hushed-waiting w) ≡ ([] , hushed (snd (moved d n δ i l r p w)))
    by (just false) n       = refl
    by (just true)  n       = refl
    by nothing      zero    = refl
    by nothing      (suc n) = refl

  hushed-steps : (m : Nat) (s : Session A) → snd (stepped m (hushed s)) ≡ hushed (snd (stepped m s))
  hushed-steps zero    s = refl
  hushed-steps (suc m) s = trans (cong snd (stepped-+ 1 m (hushed s))) (trans (cong (λ a → snd (stepped m (snd a))) (hushed-step s)) (trans (hushed-steps m (next s)) (cong (λ a → hushed (snd a)) (sym (stepped-+ 1 m s)))))

  hushed-record : (m : Nat) (s : Session A) → recorded m (hushed s) ≡ silent (length (recorded m s))
  hushed-record zero    s = refl
  hushed-record (suc m) s = by (over-or-not s)
    where
    same = same-state s (hushed s) (hushed-same s)
    by : _ → _
    by (inl e) = trans (record-over (suc m) (hushed s) (trans (sym same) e)) (cong (λ bs → silent (length bs)) (sym (record-over (suc m) s e)))
    by (inr c) = trans (record-one m (hushed s) (trans (sym same) c)) (trans (cong (λ a → some (fst a) ∷ recorded m (snd a)) (hushed-step s))
      (trans (cong (false ∷_) (hushed-record m (next s))) (cong (λ bs → silent (length bs)) (sym (record-one m s c)))))

-- The same n transitions, the same end, and no answer in between
quiet : (n : Nat) (s : Session A) → Σ (Session A) λ s′ → Same-places s s′ × (Same-replies n s s′
      × (((N : Nat) → Ends N (resumed s) → Ends N (resumed s′)) × ((m : Nat) → recorded m (snd (stepped n s′)) ≡ silent (length (recorded m (snd (stepped n s)))))))
quiet n s = by (back n s (hushed left) (hushed-same left))
  where
  left = snd (stepped n s)
  by : _ → _
  by (s′ , (p , (r , q))) = s′ , (p , (r , ((λ N → same-end n N s s′ r λ m → trans (same-state _ _ (hushed-same (snd (stepped m left)))) (cong state-of (trans (sym (hushed-steps m left)) (cong (λ s → snd (stepped m s)) (sym q))))) ,
                                  λ m → trans (cong (recorded m) q) (hushed-record m left))))

------------------------------------------------------------------------
-- As many transitions without an answer as one likes

private
  loop : Nat → Tree A
  loop zero    = fail
  loop (suc d) = choice [] (loop d) (loop d)

  -- At least d choices on every path
  Long : Nat → Tree A → Set
  Long zero    t              = ⊤
  Long (suc d) (choice i l r) = Long d l × Long d r
  Long (suc d) _              = ⊥

  loop-long : (d : Nat) → Long {A} d (loop d)
  loop-long zero    = tt
  loop-long (suc d) = loop-long d , loop-long d

  shorter : (d : Nat) (t : Tree A) → Long (suc d) t → Long d t
  shorter zero    t              l       = tt
  shorter (suc d) (choice i l r) (a , b) = shorter d l a , shorter d r b

  Long-items : Nat → List (Item A) → Set
  Long-items d []               = ⊤
  Long-items d (item n δ t ∷ p) = Long d t × Long-items d p

  Long-waiting : Nat → List (Waiting A) → Set
  Long-waiting d []                  = ⊤
  Long-waiting d (waits δ i l r ∷ w) = (Long d l × Long d r) × Long-waiting d w

  Long-left : Nat → Session A → Set
  Long-left d (session p w) = Long-items d p × Long-waiting d w

  shorter-items : (d : Nat) (p : List (Item A)) → Long-items (suc d) p → Long-items d p
  shorter-items d []               l       = tt
  shorter-items d (item n δ t ∷ p) (a , l) = shorter d t a , shorter-items d p l

  shorter-waiting : (d : Nat) (w : List (Waiting A)) → Long-waiting (suc d) w → Long-waiting d w
  shorter-waiting d []                  l             = tt
  shorter-waiting d (waits δ i s t ∷ w) ((a , b) , l) = (shorter d s a , shorter d t b) , shorter-waiting d w l

  long-opened : (d g : Nat) (w : List (Waiting A)) (k : List (Item A)) → Long-waiting d w → Long-items d k → Long-items d (opened g w k)
  long-opened d g []                  k l             m = m
  long-opened d g (waits δ i s t ∷ w) k ((a , b) , l) m = long-opened d g w _ l (a , (b , m))

  opened-some : (g : Nat) (w : List (Waiting A)) (x : Item A) (k : List (Item A)) → state-of (session (opened g w (x ∷ k)) []) ≡ cut
  opened-some g []                  x k = refl
  opened-some g (waits δ i l r ∷ w) x k = opened-some g w _ _

  -- One transition of it
  long-step : (d : Nat) (s : Session A) → state-of s ≡ cut → Long-left (suc d) s
            → (fst (stepped 1 s) ≡ []) × ((state-of (next s) ≡ cut) × Long-left d (next s))
  long-step d (session [] []) () l
  long-step d (session [] (waits δ i s t ∷ w)) c (_ , ((a , b) , l)) = refl , (opened-some 0 w _ _ , (long-opened d 0 w _ (shorter-waiting d w l) (shorter d s a , (shorter d t b , tt)) , tt))
  long-step d (session (item n δ (ret v) ∷ p) w) c ((() , _) , _)
  long-step d (session (item n δ fail ∷ p) w)    c ((() , _) , _)
  long-step {A} d (session (item n δ (choice i s t) ∷ p) w) c (((a , b) , l) , m) = by (decided i δ) n
    where
    l′ = shorter-items d p l
    m′ = shorter-waiting d w m
    waits-too : (p : List (Item A)) → state-of (session p (waits δ i s t ∷ w)) ≡ cut
    waits-too []      = refl
    waits-too (_ ∷ _) = refl
    by : (d′ : Maybe Bool) (n : Nat) → let a = moved d′ n δ i s t p w in (fst a ≡ []) × ((state-of (snd a) ≡ cut) × Long-left d (snd a))
    by (just false) n       = refl , (refl , ((a , l′) , m′))
    by (just true)  n       = refl , (refl , ((b , l′) , m′))
    by nothing      zero    = refl , (waits-too p , (l′ , ((a , b) , m′)))
    by nothing      (suc n) = refl , (refl , ((a , (b , l′)) , m′))

  long-record : (d : Nat) (s : Session A) → state-of s ≡ cut → Long-left d s → recorded d s ≡ silent d
  long-record zero    s c l = refl
  long-record (suc d) s c l = by (long-step d s c l)
    where
    by : _ → _
    by (e , (c′ , l′)) = trans (record-one d s c) (trans (cong (λ vs → some vs ∷ recorded d (next s)) e) (cong (false ∷_) (long-record d (next s) c′ l′)))

  loop-items : Nat → List (Item A) → List (Item A)
  loop-items d []               = []
  loop-items d (item n δ t ∷ p) = item n δ (loop d) ∷ loop-items d p

  loop-waiting : Nat → List (Waiting A) → List (Waiting A)
  loop-waiting d []                  = []
  loop-waiting d (waits δ i l r ∷ w) = waits δ i (loop d) (loop d) ∷ loop-waiting d w

  loops : Nat → Session A → Session A
  loops d (session p w) = session (loop-items d p) (loop-waiting d w)

  loops-right : (d : Nat) (s : Session A) → Same-places s (loops d s) × Long-left d (loops d s)
  loops-right d (session p w) = (fst (items p) , fst (waiting w)) , (snd (items p) , snd (waiting w))
    where
    items : (p : List (Item _)) → Same-items p (loop-items d p) × Long-items d (loop-items d p)
    items []               = tt , tt
    items (item n δ t ∷ p) = (refl , (refl , fst (items p))) , (loop-long d , snd (items p))
    waiting : (w : List (Waiting _)) → Same-waiting w (loop-waiting d w) × Long-waiting d (loop-waiting d w)
    waiting []                  = tt , tt
    waiting (waits δ i l r ∷ w) = (refl , (refl , fst (waiting w))) , ((loop-long d , loop-long d) , snd (waiting w))

long : (n : Nat) (s : Session A) → state-of (snd (stepped n s)) ≡ cut → (d : Nat)
     → Σ (Session A) λ s′ → Same-places s s′ × (Same-replies n s s′ × (recorded d (snd (stepped n s′)) ≡ silent d))
long n s c d = by (back n s (loops d left) (fst (loops-right d left)))
  where
  left = snd (stepped n s)
  by : _ → _
  by (s′ , (p , (r , q))) = s′ , (p , (r , trans (cong (recorded d) q) (long-record d (loops d left) (trans (sym (same-state left (loops d left) (fst (loops-right d left)))) c) (snd (loops-right d left)))))
