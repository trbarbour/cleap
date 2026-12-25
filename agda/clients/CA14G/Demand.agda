{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA14G, what a client gets that asks for some answers, and then for more. At every
-- moment each derivation of the tree is behind one answer that was given, one that is
-- held, or one subtree that is pending or waits, and behind no other. So no answer is
-- lost or given twice, however the client asks. And no answer is out of reach: all answers
-- up to a limit m are found after as many transitions as a search with that limit takes,
-- and one for each round. So a subtree to the left counts only as far as the limit goes.
module CA14G.Demand where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11F.Machine using (Item; item; onto; length)
open import CA11F.Meaning using (onto-[])
open import CA11F.Work using (total; cost; +-assoc)
open import CA14G.Machine
open import CA14G.Bands
open import CA14G.Counts using (no-repeat)
open import CA14G.Rounds using (Empty; module Kept)
open Keep

private variable
  A : Set
  v : A

------------------------------------------------------------------------
-- The derivations behind a state

pendingᴰ : List (Item A) → A → Set
pendingᴰ []               v = ⊥
pendingᴰ (item n δ t ∷ k) v = Derivation δ t v ⊎ pendingᴰ k v

waitingᴰ : List (Waiting A) → A → Set
waitingᴰ []                   v = ⊥
waitingᴰ (waits δ i l r ∷ ws) v = DerivationC nothing δ i l r v ⊎ waitingᴰ ws v

Behind : State A → A → Set
Behind (state vs k ws) v = (v ∈ vs) ⊎ (pendingᴰ k v ⊎ waitingᴰ ws v)

private
  flip : {B C : Set} → B ≅ C → C ≅ B
  flip f = iso (from f) (to f) (to-from f) (from-to f)

  assoc : {B C D : Set} → (B ⊎ C) ⊎ D ≅ B ⊎ (C ⊎ D)
  assoc = iso
    (λ { (inl (inl b)) → inl b ; (inl (inr c)) → inr (inl c) ; (inr d) → inr (inr d) })
    (λ { (inl b) → inl (inl b) ; (inr (inl c)) → inl (inr c) ; (inr (inr d)) → inr d })
    (λ { (inl (inl b)) → refl ; (inl (inr c)) → refl ; (inr d) → refl })
    (λ { (inl b) → refl ; (inr (inl c)) → refl ; (inr (inr d)) → refl })

  left-unit : {B : Set} → ⊥ ⊎ B ≅ B
  left-unit = iso (λ { (inr b) → b ; (inl ()) }) inr (λ { (inr b) → refl ; (inl ()) }) (λ _ → refl)

  right-unit : {B : Set} → B ⊎ ⊥ ≅ B
  right-unit = iso (λ { (inl b) → b ; (inr ()) }) inl (λ { (inl b) → refl ; (inr ()) }) (λ _ → refl)

  -- The answer that was found moves from what is pending to what is held.
  gave : {E V K W : Set} → (E ⊎ V) ⊎ (K ⊎ W) ≅ V ⊎ ((E ⊎ K) ⊎ W)
  gave = iso
    (λ { (inl (inl e)) → inr (inl (inl e)) ; (inl (inr v)) → inl v ; (inr (inl k)) → inr (inl (inr k)) ; (inr (inr w)) → inr (inr w) })
    (λ { (inr (inl (inl e))) → inl (inl e) ; (inl v) → inl (inr v) ; (inr (inl (inr k))) → inr (inl k) ; (inr (inr w)) → inr (inr w) })
    (λ { (inl (inl e)) → refl ; (inl (inr v)) → refl ; (inr (inl k)) → refl ; (inr (inr w)) → refl })
    (λ { (inr (inl (inl e))) → refl ; (inl v) → refl ; (inr (inl (inr k))) → refl ; (inr (inr w)) → refl })

  put-off : {D K W : Set} → K ⊎ (D ⊎ W) ≅ (D ⊎ K) ⊎ W
  put-off = iso
    (λ { (inl k) → inl (inr k) ; (inr (inl d)) → inl (inl d) ; (inr (inr w)) → inr w })
    (λ { (inl (inr k)) → inl k ; (inl (inl d)) → inr (inl d) ; (inr w) → inr (inr w) })
    (λ { (inl k) → refl ; (inr (inl d)) → refl ; (inr (inr w)) → refl })
    (λ { (inl (inr k)) → refl ; (inl (inl d)) → refl ; (inr w) → refl })

advance-behind  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (k : List (Item A))
                → Behind (advance vs ws n δ t k) v ≅ Behind (state vs (item n δ t ∷ k) ws) v
advanceC-behind : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (k : List (Item A))
                → Behind (advanceC d vs ws n δ i l r k) v ≅ (v ∈ vs) ⊎ ((DerivationC d δ i l r v ⊎ pendingᴰ k v) ⊎ waitingᴰ ws v)
advance-behind vs ws n δ (ret _)        k = gave
advance-behind vs ws n δ (choice i l r) k = advanceC-behind (decided i δ) vs ws n δ i l r k
advance-behind vs ws n δ fail           k = id≅ ⊎≅ (flip left-unit ⊎≅ id≅)
advanceC-behind (just false) vs ws n       δ i l r k = id≅
advanceC-behind (just true)  vs ws n       δ i l r k = id≅
advanceC-behind nothing      vs ws zero    δ i l r k = id≅ ⊎≅ put-off
advanceC-behind nothing      vs ws (suc n) δ i l r k = id≅ ⊎≅ (flip assoc ⊎≅ id≅)

opened-behind : (g : Nat) (ws : List (Waiting A)) (k : List (Item A)) → pendingᴰ (opened g ws k) v ≅ pendingᴰ k v ⊎ waitingᴰ ws v
opened-behind g []                   k = flip right-unit
opened-behind g (waits δ i l r ∷ ws) k = opened-behind g ws (item g _ l ∷ item g _ r ∷ k) ∘≅ (flip assoc ⊎≅ id≅) ∘≅ flip put-off

raised-behind : (g : Nat) (vs : List A) (ws : List (Waiting A)) → Behind (state vs (opened g ws []) []) v ≅ Behind (state vs [] ws) v
raised-behind g vs ws = id≅ ⊎≅ (right-unit ∘≅ opened-behind g ws [])

------------------------------------------------------------------------
-- Any number of transitions, through any number of rounds

ticks : (Nat → Nat) → Nat → Search A → Search A
ticks grow zero    s = s
ticks grow (suc q) s = ticks grow q (tick grow s)

tick-behind : (grow : Nat → Nat) (s : Search A) → Behind (now′ (tick grow s)) v ≅ Behind (now′ s) v
tick-behind grow (search′ g (state vs [] []))               = id≅
tick-behind grow (search′ g (state vs [] ws@(_ ∷ _)))       = raised-behind g vs ws
tick-behind grow (search′ g (state vs (item n δ t ∷ k) ws)) = advance-behind vs ws n δ t k

ticks-behind : (grow : Nat → Nat) (q : Nat) (s : Search A) → Behind (now′ (ticks grow q s)) v ≅ Behind (now′ s) v
ticks-behind grow zero    s = id≅
ticks-behind grow (suc q) s = ticks-behind grow q (tick grow s) ∘≅ tick-behind grow s

-- Nothing pending and nothing waiting.
Done : State A → Set
Done σ = Empty (now σ) × Empty (later σ)

------------------------------------------------------------------------
-- What `ask` returns: the state after some of its transitions. Either it has as many
-- answers more as were asked for, or it is where the whole quota leads.

record Asked {A : Set} (grow : Nat → Nat) (k q : Nat) (s r : Search A) : Set where
  constructor asked
  field
    used   : Nat
    within : used ≤ q
    after  : r ≡ ticks grow used s
    ending : (length (latest (now′ r)) ≡ k + length (latest (now′ s))) ⊎ (r ≡ ticks grow q s)
open Asked public

private
  stays : (grow : Nat → Nat) (q g : Nat) (vs : List A) → search′ g (state vs [] []) ≡ ticks grow q (search′ g (state vs [] []))
  stays grow zero    g vs = refl
  stays grow (suc q) g vs = stays grow q g vs

  +-suc : (m n : Nat) → m + suc n ≡ suc (m + n)
  +-suc zero    n = refl
  +-suc (suc m) n = cong suc (+-suc m n)

  later-asked : {grow : Nat → Nat} {k q : Nat} {s r : Search A} (j : Nat)
              → j + length (latest (now′ (tick grow s))) ≡ k + length (latest (now′ s)) → Asked grow j q (tick grow s) r → Asked grow k (suc q) s r
  later-asked j e (asked u w a (inl f)) = asked (suc u) w a (inl (trans f e))
  later-asked j e (asked u w a (inr f)) = asked (suc u) w a (inr f)

  -- Only an answer changes the number held, and `still` knows it.
  counted  : (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (t : Tree A) (p : List (Item A)) (k : Nat)
           → still t k + length (latest (advance vs ws n δ t p)) ≡ suc k + length vs
  countedC : (d : Maybe Bool) (vs : List A) (ws : List (Waiting A)) (n : Nat) (δ : Decisions) (i : ID) (l r : Tree A) (p : List (Item A))
           → length (latest (advanceC d vs ws n δ i l r p)) ≡ length vs
  counted vs ws n δ (ret _)        p k = +-suc k (length vs)
  counted vs ws n δ (choice i l r) p k = cong (suc k +_) (countedC (decided i δ) vs ws n δ i l r p)
  counted vs ws n δ fail           p k = refl
  countedC (just false) vs ws n       δ i l r p = refl
  countedC (just true)  vs ws n       δ i l r p = refl
  countedC nothing      vs ws zero    δ i l r p = refl
  countedC nothing      vs ws (suc n) δ i l r p = refl

ask-is : (grow : Nat → Nat) (k q : Nat) (s : Search A) → Asked grow k q s (ask grow k q s)
ask-is grow zero    q       s                                          = asked zero tt refl (inl refl)
ask-is grow (suc k) zero    s                                          = asked zero tt refl (inr refl)
ask-is grow (suc k) (suc q) (search′ g (state vs [] []))               = asked zero tt refl (inr (stays grow (suc q) g vs))
ask-is grow (suc k) (suc q) (search′ g (state vs [] ws@(_ ∷ _)))       = later-asked (suc k) refl (ask-is grow (suc k) q _)
ask-is grow (suc k) (suc q) (search′ g (state vs (item n δ t ∷ p) ws)) = later-asked (still t k) (counted vs ws n δ t p k) (ask-is grow (still t k) q _)

------------------------------------------------------------------------
-- A client: any list of requests, each for k answers within q transitions. What it asked
-- for is handed over after each one.
--
-- `requests` is a specification, for the theorems below. Don't compile it: the names in its
-- `where` become functions, and a compiled program would run the search of each request
-- again for each use (REPORT-CA11J, section 6). Programs use CA11J.Rounds.serve.

opening : Nat → Nat → Decisions → Tree A → Search A
opening n g δ t = search′ g (start n δ t)

requests : (Nat → Nat) → List (Nat × Nat) → Search A → List (List A) × Search A
requests grow []             s = [] , s
requests grow ((k , q) ∷ qs) s = (fst c ∷ fst r) , snd r
  where
  a = ask grow k q s
  c = collect (now′ a)
  r = requests grow qs (search′ (gap a) (snd c))

given : List (List A) → List A
given []         = []
given (vs ∷ vss) = vs ++ given vss

private
  ∈-onto : (vs ys : List A) → v ∈ onto vs ys ≅ (v ∈ vs) ⊎ (v ∈ ys)
  ∈-onto []       ys = flip left-unit
  ∈-onto (x ∷ vs) ys = ∈-onto vs (x ∷ ys) ∘≅ iso
    (λ { (inl a) → inl (inr a) ; (inr (inl e)) → inl (inl e) ; (inr (inr b)) → inr b })
    (λ { (inl (inr a)) → inl a ; (inl (inl e)) → inr (inl e) ; (inr b) → inr (inr b) })
    (λ { (inl a) → refl ; (inr (inl e)) → refl ; (inr (inr b)) → refl })
    (λ { (inl (inr a)) → refl ; (inl (inl e)) → refl ; (inr b) → refl })

  handed : (σ : State A) → (v ∈ fst (collect σ)) ⊎ Behind (snd (collect σ)) v ≅ Behind σ v
  handed (state vs k ws) = (∈-onto vs [] ∘≅ right-unit) ⊎≅ left-unit

  ask-behind : (grow : Nat → Nat) (k q : Nat) (s : Search A) → Behind (now′ (ask grow k q s)) v ≅ Behind (now′ s) v
  ask-behind {v = v} grow k q s = along (after a) ∘≅ ticks-behind grow (used a) s
    where
    a = ask-is grow k q s
    along : {r r′ : Search _} → r ≡ r′ → Behind (now′ r) v ≅ Behind (now′ r′) v
    along refl = id≅

requests-behind : (grow : Nat → Nat) (qs : List (Nat × Nat)) (s : Search A)
                → (v ∈ given (fst (requests grow qs s))) ⊎ Behind (now′ (snd (requests grow qs s))) v ≅ Behind (now′ s) v
requests-behind grow []             s = left-unit
requests-behind grow ((k , q) ∷ qs) s =
  (∈-++ (fst (collect (now′ a))) ⊎≅ id≅) ∘≅ assoc ∘≅ (id≅ ⊎≅ requests-behind grow qs (search′ (gap a) (snd (collect (now′ a)))))
    ∘≅ handed (now′ a) ∘≅ ask-behind grow k q s
  where a = ask grow k q s

private
  begun : (n : Nat) (δ : Decisions) (t : Tree A) → Behind (start n δ t) v ≅ Derivation δ t v
  begun n δ t = left-unit ∘≅ right-unit ∘≅ right-unit

  nothing-behind : (σ : State A) → Empty (latest σ) → Done σ → Behind σ v → ⊥
  nothing-behind (state [] [] []) e d (inl ())
  nothing-behind (state [] [] []) e d (inr (inl ()))
  nothing-behind (state [] [] []) e d (inr (inr ()))

module _ {A : Set} (grow : Nat → Nat) (n g : Nat) (δ : Decisions) (t : Tree A) (qs : List (Nat × Nat)) where

  private
    end = snd (requests grow qs (opening n g δ t))
    out = given (fst (requests grow qs (opening n g δ t)))

  -- At any time.
  accounted : {v : A} → (v ∈ out) ⊎ Behind (now′ end) v ≅ Derivation δ t v
  accounted = requests-behind grow qs (opening n g δ t) ∘≅ begun n δ t

  -- When nothing is left, the client has every answer once.
  complete : Empty (latest (now′ end)) → Done (now′ end) → {v : A} → v ∈ out ≅ Derivation δ t v
  complete e d {v} = iso inl (λ { (inl x) → x ; (inr b) → ⊥-elim (nothing-behind (now′ end) e d b) }) (λ _ → refl)
                         (λ { (inl x) → refl ; (inr b) → ⊥-elim (nothing-behind (now′ end) e d b) }) ∘≅ accounted

------------------------------------------------------------------------
-- No answer is out of reach

private
  ticks-+ : (grow : Nat → Nat) (p q : Nat) (s : Search A) → ticks grow q (ticks grow p s) ≡ ticks grow (p + q) s
  ticks-+ grow zero    q s = refl
  ticks-+ grow (suc p) q s = ticks-+ grow p q (tick grow s)

  -- As long as the round isn't over, a tick is a transition of the round.
  tick-resume : (grow : Nat → Nat) (q g : Nat) (σ : State A) → total (now σ) ≡ q → ticks grow q (search′ g σ) ≡ search′ g (resume q σ)
  tick-resume grow zero    g σ                              e = refl
  tick-resume grow (suc q) g (state vs [] ws)               e = ⊥-elim (subst (λ { zero → ⊤ ; (suc _) → ⊥ }) e tt)
  tick-resume grow (suc q) g (state vs (item n δ t ∷ k) ws) e =
    tick-resume grow q g (advance vs ws n δ t k) (suc-injective (trans (Kept.advance-work vs ws n δ t k) e))
    where
    suc-injective : {a b : Nat} → suc a ≡ suc b → a ≡ b
    suc-injective = cong (λ { zero → zero ; (suc m) → m })

module _ {A : Set} (grow : Nat → Nat) (δ : Decisions) (t : Tree A) where

  -- The round with limit m is over, or more than that: all answers with price up to m
  -- are held, and each open choice that waits is one that this limit leaves.
  Reached : Nat → Search A → Set
  Reached m s = Kept.Over δ t m (now′ s) × ({v : A} → v ∈ latest (now′ s) ≅ v ∈ answers (search m δ t))

  private
    bag : (σ : State A) → v ∈ Kept.so-far σ ≅ v ∈ latest σ
    bag σ = ∈-onto (latest σ) [] ∘≅ right-unit

    equal : {xs ys : List A} → xs ≡ ys → v ∈ xs ≅ v ∈ ys
    equal refl = id≅

  -- After exactly the transitions of a search with limit m, and r more, one for each new round.
  By : (m r : Nat) → Search A → Set
  By m r s = Reached m (ticks grow (cost m δ t + r) s)

  private
    plus-zero : (m : Nat) → m ≡ m + 0
    plus-zero zero    = refl
    plus-zero (suc m) = cong suc (plus-zero m)

    plus-suc : (m n : Nat) → suc (m + n) ≡ m + suc n
    plus-suc zero    n = refl
    plus-suc (suc m) n = cong suc (plus-suc m n)

    swap : (a r b : Nat) → (a + r) + b ≡ (a + b) + r
    swap a r zero    = trans (sym (plus-zero (a + r))) (cong (_+ r) (plus-zero a))
    swap a r (suc b) = trans (sym (plus-suc (a + r) b)) (trans (cong suc (swap a r b)) (cong (_+ r) (plus-suc a b)))

    unit : (xs : List A) → xs ++ [] ≡ xs
    unit []       = refl
    unit (x ∷ xs) = cong (x ∷_) (unit xs)

  first-limit : (n g : Nat) → By n 0 (opening n g δ t)
  first-limit n g = subst (Reached n) (sym (tick-resume grow q g (start n δ t) refl))
    (Kept.first-over δ t n q d , (flip (bag (resume q (start n δ t))) ∘≅ equal (Kept.first-answers δ t n q d)))
    where
    q = cost n δ t + 0
    d = Kept.drains q (start n δ t) (≤-refl q)

  -- From one limit to the next, the gap being what it is then. If something waits, that
  -- takes one transition for the new round, and those of the round.
  next-limit : (m : Nat) (s : Search A) → Reached m s
             → Σ Nat λ r → (r ≤ 1) × Reached (m + suc (gap s)) (ticks grow (r + total (sides (gap s) (defer m δ t))) s)
  next-limit m s@(search′ g σ@(state vs [] [])) (o , b) =
    zero , tt , subst (λ q → Reached (m + suc g) (ticks grow q s)) (cong (λ ws → total (sides g ws)) (snd o))
      (Kept.next-over δ t m g zero σ o tt , (b ∘≅ equal (sym none-added) ∘≅ together m g δ t))
    where
    none-added : answers (search m δ t) ++ band m g δ t ≡ answers (search m δ t)
    none-added = trans (cong (answers (search m δ t) ++_) (trans (sym (below m g δ t)) (cong (λ ws → found (sides g ws)) (sym (snd o))))) (unit (answers (search m δ t)))
  next-limit m s@(search′ g σ@(state vs [] ws@(_ ∷ _))) (o , b) =
    1 , tt , subst (Reached (m + suc g)) (sym (tick-resume grow q (grow g) (raise g σ) (cong total (Kept.raised-now δ t m g σ o))))
      (Kept.next-over δ t m g q σ o d ,
        (flip (bag (resume q (raise g σ))) ∘≅ equal (Kept.next-answers δ t m g q σ o d) ∘≅ ∈-++ (Kept.so-far σ) ∘≅ ((bag σ ∘≅ b) ⊎≅ id≅)
          ∘≅ flip (∈-++ (answers (search m δ t))) ∘≅ together m g δ t))
    where
    q = total (sides g (defer m δ t))
    d = Kept.drains q (raise g σ) (subst (λ k → total k ≤ q) (sym (Kept.raised-now δ t m g σ o)) (≤-refl q))

  -- For every price f: a limit m that is at least f, after at most f new rounds.
  in-reach : (n g f : Nat) → Σ Nat λ m → Σ Nat λ r → (f ≤ m) × (r ≤ f) × By m r (opening n g δ t)
  in-reach n g zero    = n , zero , tt , tt , first-limit n g
  in-reach n g (suc f) with in-reach n g f
  ... | m , r , p , p′ , h with next-limit m (ticks grow (cost m δ t + r) (opening n g δ t)) h
  ...   | r′ , one , h′ = m + suc e , r′ + r , further f m e p , few r′ r f one p′ ,
            subst (λ q → Reached (m + suc e) (ticks grow q (opening n g δ t))) spent (subst (Reached (m + suc e)) (ticks-+ grow (cost m δ t + r) _ (opening n g δ t)) h′)
    where
    e = gap (ticks grow (cost m δ t + r) (opening n g δ t))
    w = total (sides e (defer m δ t))
    spent : (cost m δ t + r) + (r′ + w) ≡ cost (m + suc e) δ t + (r′ + r)
    spent = trans (cong (cost m δ t + r +_) (comm r′ w)) (trans (sym (+-assoc (cost m δ t + r) w r′))
      (trans (cong (_+ r′) (trans (swap (cost m δ t) r w) (cong (_+ r) (no-repeat m e δ t)))) (trans (+-assoc (cost (m + suc e) δ t) r r′) (cong (cost (m + suc e) δ t +_) (comm r r′)))))
      where
      comm : (a b : Nat) → a + b ≡ b + a
      comm zero    b = plus-zero b
      comm (suc a) b = trans (cong suc (comm a b)) (plus-suc b a)
    further : (f m g : Nat) → f ≤ m → suc f ≤ m + suc g
    further zero    zero    g p = tt
    further zero    (suc m) g p = tt
    further (suc f) (suc m) g p = further f m g p
    few : (a r f : Nat) → a ≤ 1 → r ≤ f → a + r ≤ suc f
    few zero       r f one p = ≤-suc r f p
    few (suc zero) r f one p = p
