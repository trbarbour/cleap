{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA12G, part 5. The controls. The expected lists are written by hand. Each is
-- compared with three computations: the source rule, with the labels that the
-- translation reads off each derivation; the forced pair with a way through the arm, if
-- the two are compatible; and the search of the generated program.
module CA12G.Cases where

open import Kics.Base
open import Kics.Bag
open import Kics.Runtime
open import Kics.Types
open import Kics.Supplies using (sides)
open import Kics.Examples using (coinᴸ)
open import Meaning.Demand hiding (join; only)
open import Meaning.Answers using (results; complete)
open import Meaning.Decisions using (quiet-once; yield-eq)
open import Link.Follow
open import Link.Read
open import Link.Translate hiding (below)
open import CA9C.Observers using (all-answers)
open import CA9C.Cases using (positions; reports; L; R; -)
open import CA10G.Cases using (through)
open import CA11G.Match using (two)
open import CA11G.Boundary using (forceᴾ; chooseᴸ)
open import CA12G.Source
open import CA12G.Pair
open import CA12G.Programs

------------------------------------------------------------------------
-- The three computations. A report is shown as what it says of two identities.

Rows : Ty → Set
Rows τ = List (Val τ × (Maybe Bool × Maybe Bool))

private
  see : ID → ID → Decisions → Maybe Bool × Maybe Bool
  see i j δ = decided i δ , decided j δ

-- Every source derivation of a complete value, with its labels.
source-rows : ID → ID → {τ : Ty} {m : Matchᴾ ∅ τ} {f : Envᴸ ∅ → Lifted τ} {A B : Region} → Trᴾ m f A B → Rows τ
source-rows i j {τ} {m} t = each (positions (⟦ m ⟧ᴾ tt)) λ { ((_ , p) , x) → each (complete τ p) λ v →
  one (v , see i j (choicesᴾ t (to (derivationsᴾ m tt _) x))) }

-- The same from the two parts of the program, and from the whole of it.
two-ways : ID → ID → {τ : Ty} {m : Matchᴾ ∅ τ} (f : Supply → Lifted τ) {A B : Region} → Trᴾ m (λ _ → f []) A B → Rows τ → Set
two-ways i j {τ} f t rows =
    ((each (through (reports (forceᴾ (Trᴾ.g t tt))) λ ab → reports (observe τ (arm (Trᴾ.unfolds t) tt ab))) λ { ((_ , v) , δ) → one (v , see i j δ) }) ≡ rows)
  × ((each (reports (observe τ (f []))) λ { (v , δ) → one (v , see i j δ) }) ≡ rows)

three-ways : ID → ID → {τ : Ty} {m : Matchᴾ ∅ τ} (f : Supply → Lifted τ) {A B : Region} → Trᴾ m (λ _ → f []) A B → Rows τ → Set
three-ways i j f t rows = (source-rows i j t ≡ rows) × two-ways i j f t rows

-- The choice between two pairs, the coins in the two fields, and the arm's own choice.
of-pairs in-first in-second of-arm : ID
of-pairs  = p₀
in-first  = left (left p₀)
in-second = left (left (right p₀))
of-arm    = f₀

------------------------------------------------------------------------
-- 1. The arm that reads neither field needs the pair, and nothing of the fields. A
-- choice of pairs counts twice, and the choices in the fields don't count.

neither-no : three-ways of-pairs of-arm neitherOfNoᴸ neitherOfNoᵗ []
neither-no = refl , refl , refl
neither-hollow : three-ways of-pairs of-arm neitherOfHollowᴸ neitherOfHollowᵗ ((1 , - , -) ∷ [])
neither-hollow = refl , refl , refl
neither-two : three-ways of-pairs of-arm neitherOfTwoᴸ neitherOfTwoᵗ ((1 , L , -) ∷ (1 , R , -) ∷ [])
neither-two = refl , refl , refl
neither-fields : three-ways in-first in-second neitherOfFieldsᴸ neitherOfFieldsᵗ ((1 , - , -) ∷ [])
neither-fields = refl , refl , refl

------------------------------------------------------------------------
-- 2. One field. A failure counts only in the field that is read.

first-hollow : three-ways of-pairs of-arm firstOfHollowᴸ firstOfHollowᵗ []
first-hollow = refl , refl , refl
first-half : three-ways in-first in-second firstOfHalfᴸ firstOfHalfᵗ ((0 , L , -) ∷ (1 , R , -) ∷ [])
first-half = refl , refl , refl
second-half : three-ways in-first in-second secondOfHalfᴸ secondOfHalfᵗ []
second-half = refl , refl , refl
first-two : three-ways of-pairs of-arm firstOfTwoᴸ firstOfTwoᵗ ((0 , L , -) ∷ (2 , R , -) ∷ [])
first-two = refl , refl , refl

------------------------------------------------------------------------
-- 3. Both fields, or either of them by a choice of the arm's own. The source lists the
-- derivations by the parts of the pair, those without the first field first, and the
-- program lists them by its choices. So the ORDER differs here, and nothing else does.

choose-two-source : source-rows of-pairs of-arm chooseOfTwoᵗ ≡ (1 , L , R) ∷ (0 , L , L) ∷ (3 , R , R) ∷ (2 , R , L) ∷ []
choose-two-source = refl
choose-two : two-ways of-pairs of-arm chooseOfTwoᴸ chooseOfTwoᵗ ((0 , L , L) ∷ (1 , L , R) ∷ (2 , R , L) ∷ (3 , R , R) ∷ [])
choose-two = refl , refl
-- The arm's choice decides which coin is flipped at all.
choose-fields-source : source-rows in-first in-second chooseOfFieldsᵗ ≡ (0 , - , L) ∷ (1 , - , R) ∷ (0 , L , -) ∷ (1 , R , -) ∷ []
choose-fields-source = refl
choose-fields : two-ways in-first in-second chooseOfFieldsᴸ chooseOfFieldsᵗ ((0 , L , -) ∷ (1 , R , -) ∷ (0 , - , L) ∷ (1 , - , R) ∷ [])
choose-fields = refl , refl

-- Independent fields give four pairs. The source goes through the first field in the
-- outer loop, and the program through the field that the observer reads first.
swapped-source : source-rows in-first in-second swappedFieldsᵗ
               ≡ ((0 , 0) , L , L) ∷ ((1 , 0) , L , R) ∷ ((0 , 1) , R , L) ∷ ((1 , 1) , R , R) ∷ []
swapped-source = refl
swapped-program : two-ways in-first in-second swappedFieldsᴸ swappedFieldsᵗ
  (((0 , 0) , L , L) ∷ ((0 , 1) , R , L) ∷ ((1 , 0) , L , R) ∷ ((1 , 1) , R , R) ∷ [])
swapped-program = refl , refl

-- A field that is read twice is chosen once. The other one may fail.
twice-fields : three-ways in-first in-second twiceOfFieldsᴸ twiceOfFieldsᵗ (((0 , 0) , L , -) ∷ ((1 , 1) , R , -) ∷ [])
twice-fields = refl , refl , refl
twice-half : three-ways in-first in-second twiceOfHalfᴸ twiceOfHalfᵗ (((0 , 0) , L , -) ∷ ((1 , 1) , R , -) ∷ [])
twice-half = refl , refl , refl

-- The theorem's instances, for every value, and one with the labels.
twice-agrees : (v : Nat × Nat) → twoFieldsᴱ of-pair firstTwiceᴮ yieldsᴾ v ≅ Derivation [] (observePair (twiceOfFieldsᴸ [])) v
twice-agrees = closedᴾ twiceOfFieldsᴸ twiceOfFieldsᵗ
two-agrees : (v : Nat) → twoPairsᴱ of-pair neitherᴮ yieldsᴾ v ≅ Derivation [] (observeNat (neitherOfTwoᴸ [])) v
two-agrees = closedᴾ neitherOfTwoᴸ neitherOfTwoᵗ
two-labels : (v : Nat) (d : twoPairsᴱ of-pair neitherᴮ yieldsᴾ v) →
  final [] (observeNat (neitherOfTwoᴸ [])) (to (two-agrees v) d) ≈ choicesᴾ neitherOfTwoᵗ d
two-labels = closed-labels neitherOfTwoᴸ neitherOfTwoᵗ

------------------------------------------------------------------------
-- 4. Three cases that a strict reading runs together. `built` asks for the
-- constructor alone.

built : Pairᴸ → Tree ⊤
built t = demand (nat ⊗ nat) t (pairᵖ ⊥ᵖ ⊥ᵖ)

-- It is what the match forces, for any lifted pair.
built-is-force : (t : Pairᴸ) → built t ≡ (forceᴾ t >>=ᵀ λ _ → ret tt)
built-is-force (pairᴸ a b)     = refl
built-is-force (choiceᴾ i l r) = two (choice i) (built-is-force l) (built-is-force r)
built-is-force failᴾ           = refl

-- (a) Not demanded: nothing is evaluated, so a failure doesn't matter. In the source
-- this is `⇓?`, for the pair under a binder that nobody uses and for a whole match.
absent-lifted : demand (nat ⊗ nat) failᴾ none ≡ ret tt
absent-lifted = refl
absent-pair : results (bindᵉ {σ = nat ⊗ nat} noPairᴱ (sucᵉ zeroᵉ)) ≡ 1 ∷ []
absent-pair = refl
absent-match : tt ⊢ noPairᴱ of-pair neitherᴮ ⇓ᴾ? (tt , ⊥ᵖ)
absent-match = inl refl
-- (b) Failure before the pair. (c) A constructed pair whose fields fail.
before-pair : built (noPairᴸ p₀) ≡ fail
before-pair = refl
in-fields : built (hollowᴸ p₀) ≡ ret tt
in-fields = refl
-- The generated observer of pairs doesn't tell (b) from (c).
not-told-apart : observePair (noPairᴸ p₀) ≡ observePair (hollowᴸ p₀)
not-told-apart = refl
-- The match does, in the source too, and not only for these observations.
told-apart : ((v : Nat) → noPairᴱ of-pair neitherᴮ yieldsᴾ v ≅ hollowᴱ of-pair neitherᴮ yieldsᴾ v) → ⊥
told-apart f = no-derivation (from (f 1) hollow-one)
  where
  hollow-one : hollowᴱ of-pair neitherᴮ yieldsᴾ 1
  hollow-one = to (derivationsᴾ (hollowᴱ of-pair neitherᴮ) tt _) (inr (inl refl))
  no-derivation : noPairᴱ of-pair neitherᴮ yieldsᴾ 1 → ⊥
  no-derivation d = from (derivationsᴾ (noPairᴱ of-pair neitherᴮ) tt _) d

------------------------------------------------------------------------
-- 5. Two wrong readings, refuted

-- (a) To observe the whole pair before going on. It loses the answer of a hollow pair,
EagerMatch : Set
EagerMatch = (s : Supply) (t : Pairᴸ) (v : Nat) → Derivation [] (observeNat (neitherᴸ s t)) v ≅ Derivation [] (observePair t >>=ᵀ λ _ → observeNat (sucᴸ zeroᴸ)) v

not-eager : EagerMatch → ⊥
not-eager f = to (f f₀ (hollowᴸ p₀) 1) refl
-- and it counts choices that nobody reads: four answers for one.
eager-count : (all-answers (observePair (twoFieldsᴸ p₀) >>=ᵀ λ _ → observeNat (sucᴸ zeroᴸ)) ≡ 1 ∷ 1 ∷ 1 ∷ 1 ∷ []) × (all-answers (observeNat (neitherOfFieldsᴸ [])) ≡ 1 ∷ [])
eager-count = refl , refl

-- (b) To rewrite a match with a constant arm to the constant. The pair may fail,
Constant : Set
Constant = (e : Exp ∅ (nat ⊗ nat)) (v : Nat) → e of-pair neitherᴮ yieldsᴾ v ≅ _yields_ {nat} (sucᵉ zeroᵉ) v

one-one : _yields_ {nat} (sucᵉ zeroᵉ) 1
one-one = _ , inr refl , refl

not-constant : Constant → ⊥
not-constant f = from (derivationsᴾ (noPairᴱ of-pair neitherᴮ) tt _) (from (f noPairᴱ 1) one-one)

-- What does hold: the match with a constant arm has one derivation for each way of
-- constructing the pair.
constant-law : (e : Exp ∅ (nat ⊗ nat)) → tt ⊢ e ⇓ (tt , pairᵖ ⊥ᵖ ⊥ᵖ) ≅ e of-pair neitherᴮ yieldsᴾ 1
constant-law e = iso (λ d → _ , d , _ , (_ , inr refl , refl) , refl , refl) back (λ _ → refl) again
  where
  is-zero : Natᵖ → Set
  is-zero (sucᵖ zeroᵖ) = ⊤
  is-zero _            = ⊥
  back : e of-pair neitherᴮ yieldsᴾ 1 → tt ⊢ e ⇓ (tt , pairᵖ ⊥ᵖ ⊥ᵖ)
  back (_ , d , _ , (_ , inl refl , refl) , u , x) = ⊥-elim (subst is-zero (sym (cong snd x)) tt)
  back (_ , d , _ , (_ , inr refl , refl) , refl , x) = d
  again : (y : e of-pair neitherᴮ yieldsᴾ 1) → _ ≡ y
  again (_ , d , _ , (_ , inl refl , refl) , u , x) = ⊥-elim (subst is-zero (sym (cong snd x)) tt)
  again (_ , d , _ , (_ , inr refl , refl) , refl , x) = cong (λ x → _ , d , _ , (_ , inr refl , refl) , refl , x) (unique (yield-eq {∅} {nat}) refl x)

-- And (b) is wrong also of pairs that can be constructed, since they may be chosen.
ConstantIfBuilt : Set
ConstantIfBuilt = (e : Exp ∅ (nat ⊗ nat)) → tt ⊢ e ⇓ (tt , pairᵖ ⊥ᵖ ⊥ᵖ) → (v : Nat) → e of-pair neitherᴮ yieldsᴾ v ≅ _yields_ {nat} (sucᵉ zeroᵉ) v

not-constant-if-built : ConstantIfBuilt → ⊥
not-constant-if-built f = apart (trans (sym (from-to one-of-two left-way)) (trans (cong (from one-of-two) (quiet-once {τ = nat} (sucᵉ zeroᵉ) tt _ _)) (from-to one-of-two right-way)))
  where
  left-pair right-pair : tt ⊢ twoPairsᴱ ⇓ (tt , pairᵖ ⊥ᵖ ⊥ᵖ)
  left-pair  = inl (_ , inl refl , _ , inl refl , refl)
  right-pair = inr (_ , inl refl , _ , inl refl , refl)
  one-of-two = f twoPairsᴱ left-pair 1
  left-way right-way : twoPairsᴱ of-pair neitherᴮ yieldsᴾ 1
  left-way  = to (constant-law twoPairsᴱ) left-pair
  right-way = to (constant-law twoPairsᴱ) right-pair
  apart : left-way ≡ right-way → ⊥
  apart e = subst (λ { (_ , inl _ , _) → ⊤ ; (_ , inr _ , _) → ⊥ }) e tt

------------------------------------------------------------------------
-- 6. Demands. What each arm asks of the pair, on a variable that holds one.

private
  on : {τ : Ty} → Exp (∅ ▸ (nat ⊗ nat) ▸ nat ▸ nat) τ → Matchᴾ (∅ ▸ (nat ⊗ nat)) τ
  on b = var here of-pair b
  zero-one : Env (∅ ▸ (nat ⊗ nat))
  zero-one = tt , pairᵖ zeroᵖ (sucᵖ zeroᵖ)

-- The bag holds every partial result, with the demand that it makes. For the constant
-- they are `suc` of nothing and 1, and both ask for the constructor alone.
demand-neither : ⟦ on neitherᴮ ⟧ᴾ zero-one ≡ ((tt , pairᵖ ⊥ᵖ ⊥ᵖ) , sucᵖ ⊥ᵖ) ∷ ((tt , pairᵖ ⊥ᵖ ⊥ᵖ) , sucᵖ zeroᵖ) ∷ []
demand-neither = refl
demand-first : ⟦ on onlyFirstᴮ ⟧ᴾ zero-one ≡ ((tt , pairᵖ zeroᵖ ⊥ᵖ) , zeroᵖ) ∷ []
demand-first = refl
demand-second : ⟦ on onlySecondᴮ ⟧ᴾ zero-one ≡ ((tt , pairᵖ ⊥ᵖ (sucᵖ ⊥ᵖ)) , sucᵖ ⊥ᵖ) ∷ ((tt , pairᵖ ⊥ᵖ (sucᵖ zeroᵖ)) , sucᵖ zeroᵖ) ∷ []
demand-second = refl
-- Two uses of a field are joined: one asks for a successor, and the other to the end.
two-uses : (tt , pairᵖ (sucᵖ zeroᵖ) ⊥ᵖ) ⊢ on firstTwiceᴮ ⇓ᴾ ((tt , pairᵖ (sucᵖ zeroᵖ) ⊥ᵖ) , pairᵖ (sucᵖ ⊥ᵖ) (sucᵖ zeroᵖ))
two-uses = _ , (_ , inr (inr (inl refl)) , refl) , _ , (_ , inr (_ , inl refl , refl) , _ , inr (_ , inr (inl refl) , refl) , refl) , refl , refl

------------------------------------------------------------------------
-- 7. Under a caller: a pair that holds one coin of the caller's in both fields

x : ID
x = right []
shared-pair : Envᴸ (∅ ▸ (nat ⊗ nat))
shared-pair = tt , pairᴸ (coinᴸ x) (coinᴸ x)

on-variable : Trᴾ (on chooseᴮ) (λ γ → chooseᴸ f₀ (valueᴸ here γ)) nowhere (Region.below f₀)
on-variable = record { calls = λ _ → refl ; unfolds = choose-unfolds f₀ ; scrutineeᵗ = varᵗ here λ _ → refl ; bodyᵗ = chooseᵇ f₀ ; apart = λ i () }

not-mine : (i : ID) → Insideᴱ (∅ ▸ (nat ⊗ nat)) i shared-pair → (nowhere ∪ Region.below f₀) ∋ i → ⊥
not-mine i (inl ())
not-mine i (inr o) (inl ())
not-mine i (inr (inl (inl e))) (inr b) = sides [] [] [] i b ([] , e)
not-mine i (inr (inr (inl e))) (inr b) = sides [] [] [] i b ([] , e)
not-mine i (inr (inl (inr (inl ()))))
not-mine i (inr (inl (inr (inr ()))))
not-mine i (inr (inr (inr (inl ()))))
not-mine i (inr (inr (inr (inr ()))))

-- The caller has decided the coin already.
decided-x : Decisions
decided-x = (x , true) ∷ []
clear-x : (i : ID) → (nowhere ∪ Region.below f₀) ∋ i → decided i decided-x ≡ nothing
clear-x i (inl ())
clear-x i (inr (p , e)) = trans (decided-other i x true [] λ s → sides [] [] [] i (p , e) ([] , s)) refl

module Called (v : Nat) = Observed on-variable decided-x shared-pair clear-x not-mine v

-- So there is no way to 0, and two to 1: they differ in the arm's own choice.
called-answers : answers (search 9 decided-x (observeNat (chooseᴸ f₀ (snd shared-pair)))) ≡ 1 ∷ 1 ∷ []
called-answers = refl
by-first by-second : Called.Answerᴹ 1
by-first  = from (Called.through-pair 1) ((coinᴸ x , coinᴸ x) , refl , inl refl , tt)
by-second = from (Called.through-pair 1) ((coinᴸ x , coinᴸ x) , refl , inr refl , tt)
asks-first : fst by-first ≡ (tt , pairᵖ (sucᵖ zeroᵖ) ⊥ᵖ)
asks-first = refl
asks-second : fst by-second ≡ (tt , pairᵖ ⊥ᵖ (sucᵖ zeroᵖ))
asks-second = refl

-- Without the premise that the observer asks, the link is false.
asks-nothing : ((t : Pairᴸ) → demand nat (neitherᴸ f₀ t) ⊥ᵖ ≡ (forceᴾ t >>=ᵀ λ _ → demand nat (sucᴸ zeroᴸ) ⊥ᵖ)) → ⊥
asks-nothing f = subst (λ { (ret _) → ⊤ ; _ → ⊥ }) (f failᴾ) tt
