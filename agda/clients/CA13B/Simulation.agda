{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA13B, the theorem: at every pause the two machines are at the same place. Their
-- answers and statuses are equal, and their pending items correspond one by one, with
-- the same fuel, the same subtree, and stores that agree on EVERY key. So a client can't
-- tell them apart by pausing, by releasing answers or by draining, whatever the quotas.
module CA13B.Simulation where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf; put; at)
open import CA11C.Agreement using (_≃_; left-successor; right-successor) renaming (start to nothing-decided)
open import CA11F.Machine as L using (Phase; paused; finished; onto)
open import CA11F.Meaning as LM using (Drained; reported)
open import CA11F.Work as LW using (size)
open import CA13B.Machine

private variable
  A : Set

------------------------------------------------------------------------
-- The relation

infix 4 _∼_ _≈_
_∼_ : List (Item A) → List (L.Item A) → Set
[]               ∼ []                 = ⊤
(item n t x ∷ k) ∼ (L.item m δ y ∷ h) = (n ≡ m) × (t ≃ δ) × (x ≡ y) × (k ∼ h)
[]               ∼ (_ ∷ _)            = ⊥
(_ ∷ _)          ∼ []                 = ⊥

record _≈_ (σ : State A) (ρ : L.State A) : Set where
  constructor alike
  field
    answers≡  : latest σ ≡ L.latest ρ
    status≡   : seen σ ≡ L.seen ρ
    frontier∼ : frontier σ ∼ L.frontier ρ
open _≈_ public

start-alike : (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (x : Tree A) → start n t x ≈ L.start n δ x
start-alike n t δ a x = alike refl refl (refl , a , refl , tt)

------------------------------------------------------------------------
-- One transition, and any quota

advance-alike  : (vs : List A) (s : Status) (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (x : Tree A)
               → (k : List (Item A)) (h : List (L.Item A)) → k ∼ h → advance vs s n t x k ≈ L.advance vs s n δ x h
advanceC-alike : (d : Maybe Bool) (vs : List A) (s : Status) (n : Nat) (t : Trie Bool) (δ : Decisions) → t ≃ δ → (i : ID) (l r : Tree A)
               → (k : List (Item A)) (h : List (L.Item A)) → k ∼ h → advanceC d vs s n t i l r k ≈ L.advanceC d vs s n δ i l r h
advance-alike vs s n t δ a (ret v)        k h e = alike refl refl e
advance-alike vs s n t δ a (choice i l r) k h e =
  subst (λ d → advanceC (at t i) vs s n t i l r k ≈ L.advanceC d vs s n δ i l r h) (a i) (advanceC-alike (at t i) vs s n t δ a i l r k h e)
advance-alike vs s n t δ a fail           k h e = alike refl refl e
advanceC-alike (just false) vs s n       t δ a i l r k h e = alike refl refl (refl , a , refl , e)
advanceC-alike (just true)  vs s n       t δ a i l r k h e = alike refl refl (refl , a , refl , e)
advanceC-alike nothing      vs s zero    t δ a i l r k h e = alike refl refl e
advanceC-alike nothing      vs s (suc n) t δ a i l r k h e =
  alike refl refl (refl , left-successor t δ a i , refl , refl , right-successor t δ a i , refl , e)

step-alike : (σ : State A) (ρ : L.State A) → σ ≈ ρ → step σ ≈ L.step ρ
step-alike (state vs s [])               (L.state .vs .s [])                  (alike refl refl e) = alike refl refl tt
step-alike (state vs s (item n t x ∷ k)) (L.state .vs .s (L.item .n δ .x ∷ h)) (alike refl refl (refl , a , refl , e)) = advance-alike vs s n t δ a x k h e
step-alike (state vs s [])               (L.state _ _ (_ ∷ _))                (alike _ _ ())
step-alike (state vs s (_ ∷ _))          (L.state _ _ [])                     (alike _ _ ())

resume-alike : (q : Nat) (σ : State A) (ρ : L.State A) → σ ≈ ρ → resume q σ ≈ L.resume q ρ
resume-alike zero    σ                             ρ                                    e = e
resume-alike (suc q) (state vs s [])               (L.state .vs .s [])                  (alike refl refl e) = alike refl refl tt
resume-alike (suc q) (state vs s (item n t x ∷ k)) (L.state .vs .s (L.item .n δ .x ∷ h)) (alike refl refl (refl , a , refl , e)) =
  resume-alike q (advance vs s n t x k) (L.advance vs s n δ x h) (advance-alike vs s n t δ a x k h e)
resume-alike (suc q) (state vs s [])               (L.state _ _ (_ ∷ _))                (alike _ _ ())
resume-alike (suc q) (state vs s (_ ∷ _))          (L.state _ _ [])                     (alike _ _ ())

slices-alike : (m q : Nat) (σ : State A) (ρ : L.State A) → σ ≈ ρ → slices m q σ ≈ L.slices m q ρ
slices-alike zero    q σ                     ρ                         e = e
slices-alike (suc m) q (state vs s [])       (L.state .vs .s [])       (alike refl refl e) = alike refl refl tt
slices-alike (suc m) q σ@(state _ _ (_ ∷ _)) ρ@(L.state _ _ (_ ∷ _)) e = slices-alike m q (resume q σ) (L.resume q ρ) (resume-alike q σ ρ e)
slices-alike (suc m) q (state _ _ [])        (L.state _ _ (_ ∷ _))     (alike _ _ ())
slices-alike (suc m) q (state _ _ (_ ∷ _))   (L.state _ _ [])          (alike _ _ ())

------------------------------------------------------------------------
-- What a client sees of a state

same-so-far : (σ : State A) (ρ : L.State A) → σ ≈ ρ → so-far σ ≡ L.so-far ρ
same-so-far σ ρ e = cong (λ vs → onto vs []) (answers≡ e)

same-phase : (σ : State A) (ρ : L.State A) → σ ≈ ρ → phase σ ≡ L.phase ρ
same-phase (state _ _ [])      (L.state _ _ [])      e              = cong finished (status≡ e)
same-phase (state _ _ (_ ∷ _)) (L.state _ _ (_ ∷ _)) e              = refl
same-phase (state _ _ [])      (L.state _ _ (_ ∷ _)) (alike _ _ ())
same-phase (state _ _ (_ ∷ _)) (L.state _ _ [])      (alike _ _ ())

same-length : (k : List (Item A)) (h : List (L.Item A)) → k ∼ h → L.length k ≡ L.length h
same-length []      []      e               = refl
same-length (_ ∷ k) (_ ∷ h) (_ , _ , _ , e) = cong suc (same-length k h e)

same-pending : (σ : State A) (ρ : L.State A) → σ ≈ ρ → pending σ ≡ L.pending ρ
same-pending σ ρ e = same-length (frontier σ) (L.frontier ρ) (frontier∼ e)

-- A release gives the same answers and leaves states that are still alike.
collect-alike : (σ : State A) (ρ : L.State A) → σ ≈ ρ → (fst (collect σ) ≡ fst (L.collect ρ)) × (snd (collect σ) ≈ snd (L.collect ρ))
collect-alike σ ρ e = same-so-far σ ρ e , alike refl (status≡ e) (frontier∼ e)

------------------------------------------------------------------------
-- A session: a list of quotas, with a release after each slice

record Seen (A : Set) : Set where
  constructor saw
  field
    released : List A
    was      : Phase
    waiting  : Nat

session : List Nat → State A → List (Seen A) × State A
session []       σ = [] , σ
session (q ∷ qs) σ =
  let out = collect (resume q σ)
      on  = session qs (snd out)
  in  saw (fst out) (phase (snd out)) (pending (snd out)) ∷ fst on , snd on

sessionᴸ : List Nat → L.State A → List (Seen A) × L.State A
sessionᴸ []       ρ = [] , ρ
sessionᴸ (q ∷ qs) ρ =
  let out = L.collect (L.resume q ρ)
      on  = sessionᴸ qs (snd out)
  in  saw (fst out) (L.phase (snd out)) (L.pending (snd out)) ∷ fst on , snd on

-- Everything that a client is shown, slice by slice, is equal.
same-session : (qs : List Nat) (σ : State A) (ρ : L.State A) → σ ≈ ρ
             → (fst (session qs σ) ≡ fst (sessionᴸ qs ρ)) × (snd (session qs σ) ≈ snd (sessionᴸ qs ρ))
same-session []       σ ρ e = refl , e
same-session (q ∷ qs) σ ρ e with collect-alike (resume q σ) (L.resume q ρ) (resume-alike q σ ρ e)
... | vs , e′ with same-session qs _ _ e′
...   | more , last = cons (saw≡ vs (same-phase _ _ e′) (same-pending _ _ e′)) more , last
  where
  saw≡ : {vs ws : List A} {p p′ : Phase} {n m : Nat} → vs ≡ ws → p ≡ p′ → n ≡ m → saw vs p n ≡ saw ws p′ m
  saw≡ refl refl refl = refl
  cons : {B : Set} {x y : B} {xs ys : List B} → x ≡ y → xs ≡ ys → x ∷ xs ≡ y ∷ ys
  cons refl refl = refl

------------------------------------------------------------------------
-- Draining

reports : State A → Outcome A
reports σ = outcome (so-far σ) (seen σ)

nodes-of : List (Item A) → Nat
nodes-of []               = zero
nodes-of (item _ _ x ∷ k) = LW.nodes x + nodes-of k

finish : State A → State A
finish σ = resume (nodes-of (frontier σ)) σ

same-nodes : (k : List (Item A)) (h : List (L.Item A)) → k ∼ h → nodes-of k ≡ size h
same-nodes []               []                 e                    = refl
same-nodes (item _ _ x ∷ k) (L.item _ _ .x ∷ h) (_ , _ , refl , e) = cong (LW.nodes x +_) (same-nodes k h e)

finish-alike : (σ : State A) (ρ : L.State A) → σ ≈ ρ → finish σ ≈ LW.finish ρ
finish-alike σ ρ e = subst (λ m → resume m σ ≈ LW.finish ρ) (sym (same-nodes (frontier σ) (L.frontier ρ) (frontier∼ e))) (resume-alike (size (L.frontier ρ)) σ ρ e)

same-report : (σ : State A) (ρ : L.State A) → σ ≈ ρ → reports σ ≡ reported ρ
same-report σ ρ e = outcome≡ (same-so-far σ ρ e) (status≡ e)
  where
  outcome≡ : {vs ws : List A} {p q : Status} → vs ≡ ws → p ≡ q → outcome vs p ≡ outcome ws q
  outcome≡ refl refl = refl

-- `finish` leaves nothing pending.
finished-all : (σ : State A) (ρ : L.State A) → σ ≈ ρ → pending (finish σ) ≡ 0
finished-all σ ρ e = trans (same-pending _ _ (finish-alike σ ρ e)) (none (LW.finish ρ) (LW.finish-drained ρ))
  where
  none : (ρ : L.State A) → Drained ρ → L.pending ρ ≡ 0
  none (L.state _ _ [])      _ = refl
  none (L.state _ _ (_ ∷ _)) ()

------------------------------------------------------------------------
-- The runtime's search is the reference

opened : (n : Nat) (x : Tree A) → start n leaf x ≈ L.start n [] x
opened n x = start-alike n leaf [] nothing-decided x

-- After any quota, finishing gives the search's own answers, order and status.
finish-agrees : (q n : Nat) (x : Tree A) → reports (finish (resume q (start n leaf x))) ≡ search n [] x
finish-agrees q n x = trans (same-report _ _ (finish-alike _ _ (resume-alike q _ _ (opened n x)))) (LW.finish-agrees q n [] x)

-- With releases on the way: all chunks in turn, then what draining adds.
given : List (Seen A) → List A
given []               = []
given (saw vs _ _ ∷ c) = vs ++ given c

sessionᴸ-means : (qs : List Nat) (ρ : L.State A) → join (outcome (given (fst (sessionᴸ qs ρ))) exhausted) LM.⟦ snd (sessionᴸ qs ρ) ⟧ ≡ LM.⟦ ρ ⟧
sessionᴸ-means []       ρ = refl
sessionᴸ-means (q ∷ qs) ρ =
  trans (LM.join-assoc (outcome (fst out) exhausted) (outcome (given (fst (sessionᴸ qs (snd out)))) exhausted) _)
    (trans (cong (join (outcome (fst out) exhausted)) (sessionᴸ-means qs (snd out)))
      (trans (LM.collect-means (L.resume q ρ)) (LM.resume-means q ρ)))
  where out = L.collect (L.resume q ρ)

release-agrees : (qs : List Nat) (n : Nat) (x : Tree A)
               → join (outcome (given (fst (session qs (start n leaf x)))) exhausted) (reports (finish (snd (session qs (start n leaf x))))) ≡ search n [] x
release-agrees qs n x with same-session qs (start n leaf x) (L.start n [] x) (opened n x)
... | chunks , last =
  trans (cong (λ c → join (outcome (given c) exhausted) (reports (finish (snd (session qs (start n leaf x)))))) chunks)
    (trans (cong (join (outcome (given (fst (sessionᴸ qs (L.start n [] x)))) exhausted))
             (trans (same-report _ _ (finish-alike _ _ last)) (LW.finish-reports (snd (sessionᴸ qs (L.start n [] x))))))
      (trans (sessionᴸ-means qs (L.start n [] x)) (LM.start-means n [] x)))
