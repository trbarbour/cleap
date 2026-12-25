{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA16B, the theorem: a client of the compressed machine that uses each state once
-- is given each occurrence once, and the label of what it is given is the derivation that
-- CA13C's client gets at the same place. Labels are only in a ghost beside the run.
module CA16B.Once where

open import Kics.Base
open import Kics.Bag hiding (keep)
open import Kics.Runtime
open import CA11C.Compressed using (Trie; leaf)
open import CA11C.Agreement using () renaming (start to nothing-decided)
open import CA11E.Price using (price)
open import CA11F.Machine as L using ()
open import CA11F.Meaning as LM using (++-assoc)
open import CA11F.Labelled as LL using (Entry; values; read)
open import CA13B.Machine
open import CA13B.Simulation using (_≈_; answers≡; status≡; frontier∼; opened; same-so-far)
open import CA13C.Delivery as LD using (go; take; Trace; flat)
open import CA13C.Ghost as LG using (chunks; flat-erase)
open import CA16B.Names
open import CA16B.Run

module _ {A : Set} {D : A → Set} where

  record Ghost : Set where
    constructor ghost
    field
      history : List (List (Entry D))       -- one list for each release
      live    : State⁺ D
  open Ghost public

  follow : Trace → Ghost → Ghost
  follow []         g           = g
  follow (go q ∷ τ) (ghost h σ) = follow τ (ghost h (resume⁺ q σ))
  follow (take ∷ τ) (ghost h σ) = follow τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ))

  ----------------------------------------------------------------------
  -- Without the labels: the releases of the compressed machine, one by one, and its state

  private
    chunks-++ : (h g : List (List (Entry D))) → chunks (h ++ g) ≡ chunks h ++ chunks g
    chunks-++ []       g = refl
    chunks-++ (es ∷ h) g = cong (values es ∷_) (chunks-++ h g)

  live-erase : (τ : Trace) (g : Ghost) → erase (live (follow τ g)) ≡ after τ (erase (live g))
  live-erase []         g           = refl
  live-erase (go q ∷ τ) (ghost h σ) = trans (live-erase τ (ghost h (resume⁺ q σ))) (cong (after τ) (resume-erase q σ))
  live-erase (take ∷ τ) (ghost h σ) = live-erase τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ))

  history-erase : (τ : Trace) (g : Ghost) → chunks (history (follow τ g)) ≡ chunks (history g) ++ releases τ (erase (live g))
  history-erase []         g           = sym (LM.++-[] (chunks (history g)))
  history-erase (go q ∷ τ) (ghost h σ) =
    trans (history-erase τ (ghost h (resume⁺ q σ))) (cong (λ ρ → chunks h ++ releases τ ρ) (resume-erase q σ))
  history-erase (take ∷ τ) (ghost h σ) =
    trans (history-erase τ (ghost (h ++ (so-far⁺ σ ∷ [])) (emptied⁺ σ)))
    (trans (cong (_++ later) (chunks-++ h (so-far⁺ σ ∷ [])))
    (trans (++-assoc (chunks h) (values (so-far⁺ σ) ∷ []) later)
           (cong (λ xs → chunks h ++ (xs ∷ later)) (so-far-erase σ))))
    where later = releases τ (emptied (erase σ))

  given-from : Trace → State⁺ D → List (Entry D)
  given-from τ σ = flat (history (follow τ (ghost [] σ)))

  given-from-erase : (τ : Trace) (σ : State⁺ D) → values (given-from τ σ) ≡ delivered τ (erase σ)
  given-from-erase τ σ = trans (flat-erase (history (follow τ (ghost [] σ)))) (cong flat (history-erase τ (ghost [] σ)))

  ----------------------------------------------------------------------
  -- With the labels: chunk by chunk what CA13C's client is given, after every trace

  follow-alike : (τ : Trace) (h : List (List (Entry D))) (σ : State⁺ D) (ρ : LL.State⁺ D) → σ ≈⁺ ρ
               → (history (follow τ (ghost h σ)) ≡ LG.history (LG.follow τ (LG.ghost h ρ)))
               × (live (follow τ (ghost h σ)) ≈⁺ LG.live (LG.follow τ (LG.ghost h ρ)))
  follow-alike []         h σ ρ u = refl , u
  follow-alike (go q ∷ τ) h σ ρ u = follow-alike τ h (resume⁺ q σ) (LL.resume⁺ q ρ) (resume-alike⁺ q σ ρ u)
  follow-alike (take ∷ τ) h (state⁺ es s k) (LL.state⁺ .es .s h′) (alike⁺ refl refl u) =
    follow-alike τ (h ++ (L.onto es [] ∷ [])) (state⁺ [] s k) (LL.state⁺ [] s h′) (alike⁺ refl refl u)

------------------------------------------------------------------------
-- Statements about the positions of a list whose entries have labels

module _ {A : Set} {D : A → Set} where

  label-in : (es : List (Entry D)) (xs : List A) → values es ≡ xs → {v : A} → v ∈ xs → D v
  label-in es xs p {v} x = read es (subst (v ∈_) (sym p) x)

  -- One position has the label, and it is the only one.
  Exactly : (es : List (Entry D)) (xs : List A) → values es ≡ xs → {v : A} → D v → Set
  Exactly es xs p {v} e = Σ (v ∈ xs) λ x → (label-in es xs p x ≡ e) × ((y : v ∈ xs) → label-in es xs p y ≡ e → y ≡ x)

  AtMost : (es : List (Entry D)) (xs : List A) → values es ≡ xs → A → Set
  AtMost es xs p v = (x y : v ∈ xs) → label-in es xs p x ≡ label-in es xs p y → x ≡ y

  AllOf : (P : {v : A} → D v → Set) (es : List (Entry D)) (xs : List A) → values es ≡ xs → A → Set
  AllOf P es xs p v = (x : v ∈ xs) → P (label-in es xs p x)

  -- They depend on the entries alone.
  exactly-moves : {es fs : List (Entry D)} {xs ys : List A} → es ≡ fs → (p : values es ≡ xs) (q : values fs ≡ ys) {v : A} {e : D v} → Exactly es xs p e → Exactly fs ys q e
  exactly-moves refl refl refl w = w

  at-most-moves : {es fs : List (Entry D)} {xs ys : List A} → es ≡ fs → (p : values es ≡ xs) (q : values fs ≡ ys) {v : A} → AtMost es xs p v → AtMost fs ys q v
  at-most-moves refl refl refl w = w

  all-moves : {P : {v : A} → D v → Set} {es fs : List (Entry D)} {xs ys : List A} → es ≡ fs → (p : values es ≡ xs) (q : values fs ≡ ys) {v : A}
            → AllOf P es xs p v → AllOf P fs ys q v
  all-moves refl refl refl w = w

------------------------------------------------------------------------
-- From the root of a search. `name` says what a derivation stands for, and keeps
-- derivations apart.

module Received {A : Set} {D : A → Set} (n : Nat) (x : Tree A)
                (name : (v : A) → Derivation [] x v → D v)
                (apart : (v : A) (d d′ : Derivation [] x v) → name v d ≡ name v d′ → d ≡ d′) where

  private module R = LG.Received n [] x name apart

  begun : State A
  begun = start n leaf x

  begun⁺ : State⁺ D
  begun⁺ = start⁺ n leaf x (λ v w → name v (derive nothing-decided x w))

  run-of : Trace → Ghost {D = D}
  run-of τ = follow τ (ghost [] begun⁺)

  given : Trace → List (Entry D)
  given τ = flat (history (run-of τ))

  given-erase : (τ : Trace) → values (given τ) ≡ delivered τ begun
  given-erase τ = given-from-erase τ begun⁺

  same-history : (τ : Trace) → history (run-of τ) ≡ LG.history (R.run-of τ)
  same-history τ = fst (follow-alike τ [] _ _ (start-alike⁺ n nothing-decided x name))

  same-live : (τ : Trace) → live (run-of τ) ≈⁺ LG.live (R.run-of τ)
  same-live τ = snd (follow-alike τ [] _ _ (start-alike⁺ n nothing-decided x name))

  same-given : (τ : Trace) → given τ ≡ R.given τ
  same-given τ = cong flat (same-history τ)

  label : (τ : Trace) {v : A} → v ∈ delivered τ begun → D v
  label τ = label-in (given τ) (delivered τ begun) (given-erase τ)

  -- After any trace, no label is there twice.
  at-most-once : (τ : Trace) {v : A} (p q : v ∈ delivered τ begun) → label τ p ≡ label τ q → p ≡ q
  at-most-once τ = at-most-moves (sym (same-given τ)) (R.given-erase τ) (given-erase τ) (R.at-most-once τ)

  -- Each is the name of a derivation that the fuel pays for.
  Affordable : {v : A} → D v → Set
  Affordable {v} e = Σ (Derivation [] x v) λ d → (e ≡ name v d) × (price [] x d ≤ n)

  affordable : (τ : Trace) {v : A} (p : v ∈ delivered τ begun) → Affordable (label τ p)
  affordable τ = all-moves {P = Affordable} (sym (same-given τ)) (R.given-erase τ) (given-erase τ) (R.affordable τ)

  ExactlyOnce : Trace → {v : A} → D v → Set
  ExactlyOnce τ = Exactly (given τ) (delivered τ begun) (given-erase τ)

  private
    there : (τ : Trace) → Settled (after τ begun) → LD.Settled (LD.after τ (L.start n [] x))
    there τ = to-reference _ _ (after-alike τ _ _ (opened n x))

  -- At the end, each derivation that the fuel pays for has one position and no other.
  exactly-once : (τ : Trace) → Settled (after τ begun) → {v : A} (d : Derivation [] x v) → price [] x d ≤ n → ExactlyOnce τ (name v d)
  exactly-once τ s d p = exactly-moves (sym (same-given τ)) (R.given-erase τ) (given-erase τ) (R.exactly-once τ (there τ s) d p)

  -- And when the state then says `exhausted`, every derivation has.
  exactly-once-all : (τ : Trace) → Settled (after τ begun) → Exhausted (seen (after τ begun)) → {v : A} (d : Derivation [] x v) → ExactlyOnce τ (name v d)
  exactly-once-all τ s e d = exactly-moves (sym (same-given τ)) (R.given-erase τ) (given-erase τ)
    (R.exactly-once-all τ (there τ s) (subst Exhausted (status≡ (after-alike τ _ _ (opened n x))) e) d)

------------------------------------------------------------------------
-- A state used twice. `σ` may be any state that corresponds to one of the reference, so
-- any that a run from a root goes through.

module _ {A : Set} where

  -- What a state still owes its client.
  owes : State A → List A
  owes σ = so-far σ ++ answers (rest (frontier σ))

  private
    owes-means : (σ : State A) (ρ : L.State A) → σ ≈ ρ → owes σ ≡ answers LM.⟦ ρ ⟧
    owes-means σ ρ e = trans (both-lists (same-so-far σ ρ e) (cong answers (same-rest _ _ (frontier∼ e)))) (LM.onto-[] (L.latest ρ) _)
      where
      both-lists : {as bs cs ds : List A} → as ≡ bs → cs ≡ ds → as ++ cs ≡ bs ++ ds
      both-lists refl refl = refl

  -- Each client that goes on from it to the end is given all of that.
  pays : (τ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → Settled (after τ σ) → delivered τ σ ≡ owes σ
  pays τ σ ρ e s = trans (cong flat (same-releases τ σ ρ e))
    (trans (LD.settled-all τ ρ (to-reference _ _ (after-alike τ σ ρ e) s)) (sym (owes-means σ ρ e)))

  -- Taking the answers and then going on from the state before gives those again.
  replay-adds : (τ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → Settled (after τ σ) → fst (collect σ) ++ delivered τ σ ≡ so-far σ ++ owes σ
  replay-adds τ σ ρ e s = cong (so-far σ ++_) (pays τ σ ρ e s)

  -- Two clients of one state get everything twice between them.
  shared : (τ κ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → Settled (after τ σ) → Settled (after κ σ) → delivered τ σ ++ delivered κ σ ≡ owes σ ++ owes σ
  shared τ κ σ ρ e s u = trans (cong (_++ delivered κ σ) (pays τ σ ρ e s)) (cong (owes σ ++_) (pays κ σ ρ e u))

  -- Going back is harmless when nothing was taken from the old state: only the last way is kept.
  either-way : (τ κ : Trace) (σ : State A) (ρ : L.State A) → σ ≈ ρ → Settled (after τ σ) → Settled (after κ σ) → delivered τ σ ≡ delivered κ σ
  either-way τ κ σ ρ e s u = trans (pays τ σ ρ e s) (sym (pays κ σ ρ e u))

-- The same with names: the occurrences that come again are those that were waiting.
module _ {A : Set} {D : A → Set} where

  owes⁺ : LL.State⁺ D → List (Entry D)
  owes⁺ ρ = LL.so-far⁺ ρ ++ LL.rest⁺ (LL.frontier⁺ ρ)

  replay-names : (τ : Trace) (σ : State⁺ D) (ρ : LL.State⁺ D) → σ ≈⁺ ρ → Settled (after τ (erase σ))
               → so-far⁺ σ ++ given-from τ σ ≡ so-far⁺ σ ++ owes⁺ ρ
  replay-names τ σ ρ u s = cong (so-far⁺ σ ++_)
    (trans (cong flat (fst pair))
    (trans (sym (LM.++-[] _))
    (trans (cong (flat (LG.history end) ++_) (sym (none (LG.live end) finished)))
    (trans (LG.follow-whole τ (LG.ghost [] ρ)) (sym (LM.onto-[] (LL.latest⁺ ρ) _))))))
    where
    pair = follow-alike τ [] σ ρ u
    end = LG.follow τ (LG.ghost [] ρ)
    finished : LD.Settled (LL.erase (LG.live end))
    finished = to-reference _ _ (forget-names _ _ (snd pair)) (subst Settled (sym (live-erase τ (ghost [] σ))) s)
    none : (ρ : LL.State⁺ D) → LD.Settled (LL.erase ρ) → LL.entries ρ ≡ []
    none (LL.state⁺ [] s [])      _        = refl
    none (LL.state⁺ [] s (_ ∷ _)) (() , _)
    none (LL.state⁺ (_ ∷ _) s k)  (_ , ())
