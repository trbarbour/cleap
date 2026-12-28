{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA31T, the bridge between the readers. What they have in common is one result: a reply of CA30H's
-- reader and a state of CA31I's are at the same block, with the same drawn bits, and show the same result.
-- So a reader can go on from any reply in the order of the search. The order and the number of replies
-- aren't in common: the controls have the smallest cases.
module CA31T.Bridge where

open import Kics.Base
open import Kics.Bag using (sym ; trans ; cong ; subst ; to)
open import Kics.Runtime using (ID ; Decisions ; Tree ; choice ; decided ; sameID ; search ; answers ; _≤_)
open import CA10C.Polynomials using (+-suc)
open import CA11C.Compressed using (at ; put)
open import CA13H.Language using (Val)
open import CA13H.Store using (Store ; In)
open import CA14C.Contract using (≤-or-more)
open import CA14C.Paths using (Fits ; FitsC ; reflect)
open import CA14C.Program using (Keys ; Bits ; Guards ; satisfies ; draw ; test ; when ; check)
open import CA15A.Solve using (store ; store-means ; Member)
open import CA15A.Translate using (aged ; row-aged) renaming (row to row-of)
open import CA15E.Assignments using (key-itself)
open import CA18D.Paths using (fits→ ; consistent≅)
open import CA18D.Word using (need ; shut ; open-keys ; open-keysC ; open-keys-cong ; shut-more ; length ; consistent)
open import CA19B.Plan using (Plan ; block ; split ; tree ; Route)
open import CA19B.Told using (satisfies-++)
open import CA20C.Assign using (assigned ; fate ; fateC ; side)
open import CA20C.Ends using (End ; won ; lost ; halted ; step ; Yields ; outcome-of)
open import CA23G.Cursor
open import CA27P.Blocks using () renaming (chosen to chosen-row)
open import CA29G.Route using (routed ; with-end ; with-route)
open import CA27D.Exact using (indexed-right)
open import CA30I.Exact using (asked-right ; told-right ; price-right ; reads-on)
open import CA30I.Known using (Kept ; trie ; start ; extend ; retyped ; told-and-priced)
open import CA30I.Reader
open import CA31H.Chunks using (Blocks)
open import CA31I.Exact using (Whenever ; filled-cells ; is-row-yes ; only-its-own ; state-at ; Rightly)
open import CA31I.Place
open import CA31T.Exact
open import CA31T.Index
open import CA31T.Readers

private variable
  A B : Set
  δ ε : Decisions

private
  iff-to : {P Q : Set} → (P → Q) × (Q → P) → Q → P
  iff-to = snd

------------------------------------------------------------------------
-- 1. A path that wins has drawn a fitting row, could pay for it, and passed the guards.

module _ (α : ID → Bool) where

  -- The bits of a block on the path of this assignment
  drawn  : (n : Nat) → Decisions → Keys n → Bits n
  drawnC : Maybe Bool → (n : Nat) → Decisions → ID → Keys n → Bits (suc n)
  drawn zero    ε _        = tt
  drawn (suc n) ε (i , is) = drawnC (decided i ε) n ε i is
  drawnC (just b) n ε i is = b , drawn n ε is
  drawnC nothing  n ε i is = α i , drawn n ((i , α i) ∷ ε) is

  drawn-fits : (n : Nat) (ε : Decisions) (ks : Keys n) → Fits n ε ks (drawn n ε ks)
  drawn-fits zero    ε _        = tt
  drawn-fits (suc n) ε (i , is) = by (decided i ε)
    where
    by : (d : Maybe Bool) → FitsC d n ε i is (fst (drawnC d n ε i is)) (snd (drawnC d n ε i is))
    by (just b) = refl , drawn-fits n ε is
    by nothing  = drawn-fits n ((i , α i) ∷ ε) is

  need-more : (n : Nat) (ε : Decisions) (i : ID) (b : Bool) (is : Keys n) → decided i ε ≡ nothing → need (suc n) ε (i , is) ≡ suc (need n ((i , b) ∷ ε) is)
  need-more n ε i b is e = trans (cong (λ d → length (open-keysC (CA18D.Word.known d) n (shut ε) i is)) e) (cong (λ xs → suc (length xs)) (open-keys-cong n _ _ (λ j → sym (shut-more i b ε j)) is))

  need-same : (n : Nat) (ε : Decisions) (i : ID) (b : Bool) (is : Keys n) → decided i ε ≡ just b → need (suc n) ε (i , is) ≡ need n ε is
  need-same n ε i b is e = cong (λ d → length (open-keysC (CA18D.Word.known d) n (shut ε) i is)) e

  Wins : End A → A → Set
  Wins e v = Yields (outcome-of (snd e)) v

  -- `t` is what comes after the draws, whatever is left of the fuel.
  paid-and-passed : (n : Nat) (ks : Keys n) (f : Nat) (ε : Decisions) (t : Bits n → Tree A) (v : A) → Wins (fate α f ε (draw n ks t)) v
                  → (need n ε ks ≤ f) × Σ Nat λ g → Σ Decisions λ η → Wins (fate α g η (t (drawn n ε ks))) v
  paid-and-passed zero    _        f ε t v w = tt , f , ε , w
  paid-and-passed {A} (suc n) (i , is) f ε t v w = by (decided i ε) refl f w
    where
    Goal : Maybe Bool → Nat → Set
    Goal d f = (need (suc n) ε (i , is) ≤ f) × Σ Nat λ g → Σ Decisions λ η → Wins (fate α g η (t (drawnC d n ε i is))) v
    by : (d : Maybe Bool) → decided i ε ≡ d → (f : Nat) → Wins (fateC α d f ε i (draw n is λ β → t (false , β)) (draw n is λ β → t (true , β))) v → Goal d f
    by (just false) e f       w = subst (_≤ f) (sym (need-same n ε i false is e)) (fst P) , snd P
      where P = paid-and-passed n is f ε (λ β → t (false , β)) v w
    by (just true)  e f       w = subst (_≤ f) (sym (need-same n ε i true is e)) (fst P) , snd P
      where P = paid-and-passed n is f ε (λ β → t (true , β)) v w
    by nothing      e zero    ()
    by nothing      e (suc f) w = subst (_≤ suc f) (sym (need-more n ε i (α i) is e)) (fst P) , snd P
      where
      one : (a : Bool) → α i ≡ a → Wins (side a (fate α f ((i , false) ∷ ε) (draw n is λ β → t (false , β))) (fate α f ((i , true) ∷ ε) (draw n is λ β → t (true , β)))) v
          → Wins (fate α f ((i , a) ∷ ε) (draw n is λ β → t (a , β))) v
      one false _ w = w
      one true  _ w = w
      P = paid-and-passed n is f ((i , α i) ∷ ε) (λ β → t (α i , β)) v (one (α i) refl w)

  passed-guards : (n : Nat) (gs : Guards n) (β : Bits n) (u v : A) (f : Nat) (ε : Decisions) → Wins (fate α f ε (test n gs β (Kics.Runtime.ret u))) v → (satisfies n gs β ≡ true) × (u ≡ v)
  passed-guards n []       β u v f ε w = refl , w
  passed-guards n (g ∷ gs) β u v f ε w = by (check n β g) w
    where
    by : (b : Bool) → Wins (fate α f ε (when b (test n gs β (Kics.Runtime.ret u)))) v → ((b && satisfies n gs β) ≡ true) × (u ≡ v)
    by true  w = passed-guards n gs β u v f ε w
    by false ()

------------------------------------------------------------------------
-- 2. The index of a block gives these bits too.

module _ (m : Nat) (ws : Keys m) (δ₀ : Decisions) (ρ : Bits m) where

  private
    α : ID → Bool
    α = assigned m ws δ₀ ρ

  bits-right : (n : Nat) (T : Seen) (ks : Keys n) (ε : Decisions) → Stands-for m ws δ₀ ρ T ε → bits-of m ws δ₀ n (script m ws δ₀ n T ks) ρ ≡ drawn α n ε ks
  bits-right zero    T _        ε h = refl
  bits-right (suc n) T (i , is) ε h = by (at T i) (decided i ε) (h i)
    where
    two : {a b : Bool} {σ τ : Bits n} → a ≡ b → σ ≡ τ → _≡_ {A = Bits (suc n)} (a , σ) (b , τ)
    two refl refl = refl
    by : (s : Maybe (Maybe Bool)) (d : Maybe Bool) → meaning m ws δ₀ ρ s (α i) ≡ d → bits-of m ws δ₀ (suc n) (scriptC m ws δ₀ s n T i is) ρ ≡ drawnC α d n ε i is
    by (just (just b)) _ refl = two refl (bits-right n T is ε h)
    by (just nothing)  _ refl = two (source-right m ws δ₀ ρ i) (bits-right n T is ε h)
    by nothing         _ refl = two (source-right m ws δ₀ ρ i) (bits-right n (put i nothing T) is ((i , α i) ∷ ε) (drawn-now m ws δ₀ ρ T i h))

------------------------------------------------------------------------
-- 3. A block takes such a row back.

module _ {A : Set} (F : Nat) where

  Shows : A → Maybe (At {A} F) → Set
  Shows v m = Σ (At {A} F) λ s → (m ≡ just s) × (shown F s ≡ v)

  block-takes : (t n : Nat) (K : Kept ε) (ks : Keys n) (gs : Guards n) (g : Bits n → A) (rs : List (Ready A)) (β : Bits n)
              → t + need n ε ks ≤ F → consistent n ε ks β ≡ true → satisfies n gs β ≡ true → Shows (g β) (standing F (cells n (aged n β)) (just (ready t K n ks gs g , rs)))
  block-takes {ε} t n K ks gs g rs β paid fit pass = at-price (t + snd gk) (cong (t +_) (price-right n K ks))
    where
    r = ready t K n ks gs g
    gk = told-and-priced n K ks
    bs = cells n (aged n β)
    both : satisfies n (fst gk ++ gs) β ≡ true
    both = trans (satisfies-++ n (fst gk) gs β) (trans (cong (_&& satisfies n gs β) (trans (cong (λ cs → satisfies n cs β) (told-right n K ks)) (trans (indexed-right n ε ks β) fit))) pass)
    member : Member n (store n (fst gk ++ gs)) (aged n β)
    member = iff-to (store-means n (fst gk ++ gs) (aged n β)) (subst (λ β → CA14C.Program.Sat n β (fst gk ++ gs)) (sym (row-aged n β)) (to (reflect n (fst gk ++ gs) β) both))
    solved : (m : Maybe (Store n)) → Member n m (aged n β) → Shows (g β) (refilled F r m (filled n bs) rs)
    solved nothing  ()
    solved (just σ) i = at-row r σ (aged n β) rs
      , trans (cong (λ v → refilled F r (just σ) v rs) (filled-cells n (aged n β))) (cong (λ b → if-row F b (at-row r σ (aged n β) rs)) (is-row-yes n σ (aged n β) i))
      , cong g (row-aged n β)
    at-price : (k : Nat) → k ≡ t + need n ε ks → Shows (g β) (settling F bs r (fst gk) k (≤-or-more k F) rs)
    at-price k e = by (≤-or-more k F)
      where
      never : (k f : Nat) → k ≤ f → suc f ≤ k → ⊥
      never zero    f       _ ()
      never (suc k) zero    () _
      never (suc k) (suc f) h l = never k f h l
      by : (c : Paid {A} F k) → Shows (g β) (settling F bs r (fst gk) k c rs)
      by (inl _) = solved (store n (fst gk ++ gs)) member
      by (inr l) = no (never k F (subst (_≤ F) (sym e) paid) l)
        where
        no : ⊥ → _
        no ()

------------------------------------------------------------------------
-- 4. THE BRIDGE. A row that wins leads CA31I's reader to a state that shows the row's result.

module _ {A : Set} (m : Nat) (ws : Keys m) (δ₀ : Decisions) (ρ : Bits m) (F : Nat) where

  private
    α : ID → Bool
    α = assigned m ws δ₀ ρ

  leads : (t f : Nat) → t + f ≡ F → (K : Kept ε) (p : Plan A) (rs : List (Ready A)) (v : A) → Wins α (fate α f ε (tree p)) v
        → Shows F v (standing F (cells-at m ws δ₀ (splits m ws δ₀ K p) ρ) (down t K p (chosen m ws δ₀ (splits m ws δ₀ K p) ρ) rs))
  leads {ε} t f sum K (block n ks gs g) rs v w = subst (λ β → Shows F v (standing F (cells n (aged n β)) (just (ready t K n ks gs g , rs)))) (sym (bits-right m ws δ₀ ρ n _ ks ε (at-first m ws δ₀ ρ K)))
    (subst (λ u → Shows F u (standing F (cells n (aged n β)) (just (ready t K n ks gs g , rs)))) (snd G)
      (block-takes F t n K ks gs g rs β (subst (t + need n ε ks ≤_) sum (more t (fst P))) (back-to (fits→ n ε ks β (drawn-fits α n ε ks))) (fst G)))
    where
    β = drawn α n ε ks
    P = paid-and-passed α n ks f ε (λ β → test n gs β (Kics.Runtime.ret (g β))) v w
    G = passed-guards α n gs β (g β) v (fst (snd P)) (fst (snd (snd P))) (snd (snd (snd P)))
    back-to = Kics.Bag.from (consistent≅ n ε ks β)
    more : (t : Nat) {a b : Nat} → a ≤ b → t + a ≤ t + b
    more zero    h = h
    more (suc t) h = more t h
  leads {ε} t f sum K (split i p q) rs v w = by (at (trie K) i) f sum (subst (λ d → Wins α (fateC α d f ε i (tree p) (tree q)) v) (sym (asked-right K i)) w)
    where
    Goal : Maybe Bool → Set
    Goal d = Shows F v (standing F (cells-at m ws δ₀ (splitsC m ws δ₀ d K i p q) ρ) (downC d t K i p q (chosen m ws δ₀ (splitsC m ws δ₀ d K i p q) ρ) rs))
    by : (d : Maybe Bool) (f : Nat) → t + f ≡ F → Wins α (fateC α d f ε i (tree p) (tree q)) v → Goal d
    by (just false) f       s w = leads t f s K p rs v w
    by (just true)  f       s w = leads t f s K q rs v w
    by nothing      zero    s ()
    by nothing      (suc f) s w = to-side (α i) (source-right m ws δ₀ ρ i) w
      where
      d = splits m ws δ₀ (extend K i false) p
      e = splits m ws δ₀ (extend K i true) q
      Ends-at : Bool → Set
      Ends-at a = Shows F v (standing F (cells-atC m ws δ₀ a d e ρ) (downC nothing t K i p q (chosenC m ws δ₀ a d e ρ) rs))
      found : (a : Bool) → sameID i i ≡ true → (π : Route) → downC nothing t K i p q ((i , a) ∷ π) rs ≡ turn true a t K i p q π rs
      found a h π = cong (λ c → turn c a t K i p q π rs) h
      s′ = trans (sym (+-suc t f)) s
      into : (a : Bool) → Wins α (side a (fate α f ((i , false) ∷ ε) (tree p)) (fate α f ((i , true) ∷ ε) (tree q))) v → Ends-at a
      into false w = subst (λ x → Shows F v (standing F (cells-at m ws δ₀ d ρ) x)) (sym (found false (key-itself i) _)) (leads (suc t) f s′ (extend K i false) p _ v w)
      into true  w = subst (λ x → Shows F v (standing F (cells-at m ws δ₀ e ρ) x)) (sym (found true (key-itself i) _)) (leads (suc t) f s′ (extend K i true) q rs v w)
      to-side : (a : Bool) → value-of m (source m ws δ₀ i) ρ ≡ a → Wins α (side a (fate α f ((i , false) ∷ ε) (tree p)) (fate α f ((i , true) ∷ ε) (tree q))) v → Goal nothing
      to-side a e w = subst Ends-at (sym e) (into a w)

module _ {A : Set} (m : Nat) (ws : Keys m) (δ : Decisions) (f : Nat) (p : Plan A) where

  -- For each reply of the first reader, the second one stands at a state that shows its result. The state is
  -- one that its own reading comes to, and the next results are those of the search from there on.
  record Goes-on (I : Index m ws δ p) (ρ : Bits m) (v : A) : Set where
    field
      state  : At {A} f
      there  : back-with m ws δ f p I (place-at m ws δ f p I ρ) ≡ just state
      shows  : shown f state ≡ v
      passed : Nat
      by-it  : state-at f δ p passed ≡ just state
      then   : (k : Nat) → on-from m ws δ f p I k ρ ≡ firsts k (without passed (answers (search f δ (tree p))))

  from-row : (I : Index m ws δ p) (ρ : Bits m) (r : Route) (v : A) → followed m ws δ (Index.shared I) f ρ ≡ (r , won v) → Goes-on I ρ v
  from-row I@(index _ refl) ρ r v e = record { state = s ; there = trans (back-right m ws δ f p I x) stands ; shows = snd (snd S) ; passed = q ; by-it = reached ; then = next }
    where
    x = place-at m ws δ f p I ρ
    wins : Wins (assigned m ws δ ρ) (fate (assigned m ws δ ρ) f δ (tree p)) v
    wins = subst (λ e → Wins (assigned m ws δ ρ) e v) (trans (sym e) (followed-right m ws δ ρ (start δ) p f)) refl
    S = leads m ws δ ρ f 0 f refl (start δ) p [] v wins
    s = fst S
    stands : back f δ p x ≡ just s
    stands = fst (snd S)
    own-state : Whenever (Rightly f δ p x) (just s)
    own-state = subst (Whenever (Rightly f δ p x)) stands (only-its-own f δ p x)
    q = fst (snd own-state)
    reached : state-at f δ p q ≡ just s
    reached = snd (snd own-state)
    next : (k : Nat) → on-from m ws δ f p I k ρ ≡ firsts k (without q (answers (search f δ (tree p))))
    next k = trans (cong (ask (shown f) (after f) k) (trans (back-right m ws δ f p I x) stands)) (trans (cong (ask (shown f) (after f) k) (sym reached)) (reads-on f δ p q k))

  -- So for the reply to any number, out of any solved blocks
  from-reply : (I : Index m ws δ p) (bs : Blocks m ws δ f p) (k : Nat) → Whenever (λ w → Goes-on I (fst w) (snd (snd w))) (routed m ws δ f p bs k)
  from-reply I@(index _ refl) bs k = by (chosen-row m bs k)
    where
    ended : (ρ : Bits m) (e : End A) → followed m ws δ (Index.shared I) f ρ ≡ e → Whenever (λ w → Goes-on I (fst w) (snd (snd w))) (with-end m ws δ f p ρ e)
    ended ρ (r , won v)  h = from-row I ρ r v h
    ended ρ (r , lost)   h = tt
    ended ρ (r , halted) h = tt
    by : (r : Maybe _) → Whenever (λ w → Goes-on I (fst w) (snd (snd w))) (with-route m ws δ f p r)
    by nothing        = tt
    by (just (ρ , _)) = ended ρ _ (followed-right m ws δ ρ (start δ) p f)
