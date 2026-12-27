{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA27G, the theorems. After any numbers, in any order, the index answers each number as
-- CA25F's selection does from the start. Coverage isn't needed for that. With it, the answers
-- are the rows of CA24L's table that won. An answered number costs nothing new the next time.
module CA27G.Exact where

open import Kics.Base
open import Agda.Builtin.Nat using (_-_ ; _<_)
open import Kics.Bag using (sym ; trans ; cong ; subst)
open import Kics.Runtime using (ID ; Tree ; Decisions ; sameID ; decided)
open import CA14C.Program using (Keys ; Bits ; map ; flip)
open import CA18D.Keyed using (bit-of)
open import CA18D.Word using (shut ; shut-more ; sameID-self)
open import CA20C.Ends using (End ; won ; lost ; halted ; ends)
open import CA20C.Partition using (Covers)
open import CA22G.Exact using (_!_)
open import CA22G.Success using (ladder ; rest)
open import CA22H.Exact using (member ; requested ; put-member ; tracks-start ; tracks-need)
open import CA22H.Index using (Index ; put ; start)
open import CA23P.Exact using (Agrees ; agrees ; Fits ; marked-fits)
open import CA23P.Select using (Marked ; from-index)
open import CA25F.Exact using (successes ; exact)
open import CA25F.Select using (Path ; Won ; kept ; total ; ahead ; pick ; pick-in ; paths ; won-paths ; selected)
open import CA27G.Index

private variable
  A : Set

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  or-right : (a b : Bool) → b ≡ true → (a || b) ≡ true
  or-right true  b e = refl
  or-right false b e = e

  neither : (a b : Bool) → (a || b) ≡ false → (a ≡ false) × (b ≡ false)
  neither false b e = refl , e
  neither true  b ()

------------------------------------------------------------------------
-- 1. The marks are right: a position is marked if its key is open there

-- `s` says which keys have a bit already.
Marks : (m : Nat) → Keys m → (ID → Bool) → Bits m → Set
Marks zero    _        s _            = ⊤
Marks (suc m) (i , is) s (true , fs)  = (s i ≡ false) × Marks m is (λ j → sameID j i || s j) fs
Marks (suc m) (i , is) s (false , fs) = (s i ≡ true) × Marks m is s fs

marks-right : (m : Nat) (ws : Keys m) (s : ID → Bool) (t : Index) → Agrees m ws s t → Marks m ws s (first-open m ws t)
marks-right zero    _        s t h = tt
marks-right (suc m) (i , is) s t h = go (member i t) (h i (cong (_|| requested m is i) (sameID-self i)))
  where
  further : Agrees m is s t
  further j r = h j (or-right (sameID j i) (requested m is j) r)
  closed : Agrees m is (λ j → sameID j i || s j) (put i false t)
  closed j r with sameID j i | put-member i j false t
  ... | true  | e = e
  ... | false | e = trans e (further j r)
  turned : (a b : Bool) → a ≡ flip b → b ≡ flip a
  turned _ true  refl = refl
  turned _ false refl = refl
  go : (b : Bool) → b ≡ flip (s i) → Marks (suc m) (i , is) s (first-openC b m i is t)
  go true  e = turned true (s i) e , marks-right m is _ (put i false t) closed
  go false e = turned false (s i) e , marks-right m is s t further

------------------------------------------------------------------------
-- 2. What the index stands for: at each place, the paths that a selection has there

Holds       : (m : Nat) (fs : Bits m) → Keys m → List (Path A) → Held A m fs → Set
Place-holds : (m : Nat) (fs : Bits m) → ID → Keys m → List (Path A) → Place (Held A m fs) → Set
Holds zero    _            _        cs c          = content c ≡ cs
Holds (suc m) (false , fs) (i , is) cs t          = Holds m fs is cs t
Holds (suc m) (true , fs)  (i , is) cs (unread c) = content c ≡ cs
Holds (suc m) (true , fs)  (i , is) cs (read p)   = Place-holds m fs i is cs p
Place-holds m fs i is cs (same s t)    = (s ≡ total (kept i false cs)) × ((kept i true cs ≡ kept i false cs) × Holds m fs is (kept i false cs) t)
Place-holds m fs i is cs (split s l r) = (s ≡ total (kept i false cs)) × (Holds m fs is (kept i false cs) l × Holds m fs is (kept i true cs) r)

seat-holds : (m : Nat) (fs : Bits m) (ws : Keys m) (c : Cell A) → Holds m fs ws (content c) (seat m fs c)
seat-holds zero    _            _        c = refl
seat-holds (suc m) (true , fs)  _        c = refl
seat-holds (suc m) (false , fs) (_ , is) c = seat-holds m fs is c

-- A key that no path drew takes one power from each, whatever its bit is.
undrawn : (i : ID) (b : Bool) (cs : List (Path A)) → drawn i cs ≡ false → kept i b cs ≡ halved cs
undrawn i b []                  e = refl
undrawn i b ((r , v , ss) ∷ cs) e with decided i r
... | nothing = cong ((r , v , rest ss) ∷_) (undrawn i b cs e)
undrawn i b ((r , v , ss) ∷ cs) () | just _

look-holds : (m : Nat) (fs : Bits m) (i : ID) (is : Keys m) (cs : List (Path A)) → Place-holds m fs i is cs (look m fs i cs)
look-holds {A} m fs i is cs = go (drawn i cs) refl
  where
  go : (b : Bool) → drawn i cs ≡ b → Place-holds m fs i is cs (look-at b m fs i cs)
  go true  _ = refl , seat-holds m fs is (ready (kept i false cs)) , seat-holds m fs is (later i true cs)
  go false e = cong total (sym F) , trans (undrawn i true cs e) (sym F) , subst (λ ds → Holds m fs is ds (seat m fs (ready (halved cs)))) (sym F) (seat-holds m fs is (ready (halved cs)))
    where
    F : kept i false cs ≡ halved cs
    F = undrawn i false cs e

------------------------------------------------------------------------
-- 3. One number. The answer is the selection's, and the index still stands for the same.

Correct : (m : Nat) (fs : Bits m) → Decisions → Keys m → List (Path A) → Nat → Found A m fs → Set
Correct m fs ε ws cs k (a , t) = (a ≡ pick m ε ws cs k) × Holds m fs ws cs t

private
  shut-known : (i : ID) (ε : Decisions) → shut ε i ≡ true → decided i ε ≡ just (bit-of (decided i ε))
  shut-known i ε e with decided i ε
  shut-known i ε e  | just b  = refl
  shut-known i ε () | nothing

  shut-not : (i : ID) (ε : Decisions) → shut ε i ≡ false → decided i ε ≡ nothing
  shut-not i ε e with decided i ε
  shut-not i ε () | just b
  shut-not i ε e  | nothing = refl

  more-shut : (i : ID) (b : Bool) (ε : Decisions) (s : ID → Bool) → ((j : ID) → shut ε j ≡ s j) → (j : ID) → shut ((i , b) ∷ ε) j ≡ (sameID j i || s j)
  more-shut i b ε s h j = trans (shut-more i b ε j) (cong (sameID j i ||_) (h j))

  pick-known : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (cs : List (Path A)) (k : Nat) (b : Bool) → decided i ε ≡ just b → pick (suc m) ε (i , is) cs k ≡ ahead b (pick m ε is cs k)
  pick-known m ε i is cs k b e = cong (λ c → CA25F.Select.pickC c m ε i is cs k) e

  pick-open : (m : Nat) (ε : Decisions) (i : ID) (is : Keys m) (cs : List (Path A)) (k : Nat) → decided i ε ≡ nothing
            → pick (suc m) ε (i , is) cs k ≡ pick-in (k < total (kept i false cs)) m ε i is cs (kept i false cs) (total (kept i false cs)) k
  pick-open m ε i is cs k e = cong (λ c → CA25F.Select.pickC c m ε i is cs k) e

find-right : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (s : ID → Bool) → ((j : ID) → shut ε j ≡ s j) → Marks m ws s fs
           → (cs : List (Path A)) (t : Held A m fs) → Holds m fs ws cs t → (k : Nat) → Correct m fs ε ws cs k (find m fs ε ws t k)
place-right : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (s : ID → Bool) → ((j : ID) → shut ε j ≡ s j) → Marks m is (λ j → sameID j i || s j) fs
            → (cs : List (Path A)) (p : Place (Held A m fs)) → Place-holds m fs i is cs p → (k : Nat)
            → (fst (at-place m fs ε i is p k) ≡ pick-in (k < total (kept i false cs)) m ε i is cs (kept i false cs) (total (kept i false cs)) k)
            × Holds (suc m) (true , fs) (i , is) cs (snd (at-place m fs ε i is p k))
find-right zero    _            ε _        s e q       cs c          h k = cong (λ ds → CA25F.Select.nth ds k) h , h
find-right (suc m) (false , fs) ε (i , is) s e (c , q) cs t          h k = trans (cong (ahead _) (fst r)) (sym (pick-known m ε i is cs k _ (shut-known i ε (trans (e i) c)))) , snd r
  where r = find-right m fs ε is s e q cs t h k
find-right (suc m) (true , fs)  ε (i , is) s e (c , q) cs (unread d) h k = trans (fst r) (sym (pick-open m ε i is cs k (shut-not i ε (trans (e i) c)))) , snd r
  where r = place-right m fs ε i is s e q cs (look m fs i (content d)) (subst (λ ds → Place-holds m fs i is cs (look m fs i ds)) (sym h) (look-holds m fs i is cs)) k
find-right (suc m) (true , fs)  ε (i , is) s e (c , q) cs (read p)   h k = trans (fst r) (sym (pick-open m ε i is cs k (shut-not i ε (trans (e i) c)))) , snd r
  where r = place-right m fs ε i is s e q cs p h k
place-right {A} m fs ε i is s e q cs (same _ t) (refl , w , h) k = go (k < S)
  where
  F = kept i false cs
  S = total F
  go : (b : Bool) → (fst (in-same b m fs ε i is S t k) ≡ pick-in b m ε i is cs F S k) × Holds (suc m) (true , fs) (i , is) cs (snd (in-same b m fs ε i is S t k))
  go true  = cong (ahead false) (fst r) , refl , w , snd r
    where r = find-right m fs ((i , false) ∷ ε) is _ (more-shut i false ε s e) q F t h k
  go false = cong (ahead true) (trans (fst r) (cong (λ ds → pick m ((i , true) ∷ ε) is ds (k - S)) (sym w))) , refl , w , snd r
    where r = find-right m fs ((i , true) ∷ ε) is _ (more-shut i true ε s e) q F t h (k - S)
place-right {A} m fs ε i is s e q cs (split _ l r) (refl , hl , hr) k = go (k < S)
  where
  F = kept i false cs
  S = total F
  go : (b : Bool) → (fst (in-split b m fs ε i is S l r k) ≡ pick-in b m ε i is cs F S k) × Holds (suc m) (true , fs) (i , is) cs (snd (in-split b m fs ε i is S l r k))
  go true  = cong (ahead false) (fst g) , refl , snd g , hr
    where g = find-right m fs ((i , false) ∷ ε) is _ (more-shut i false ε s e) q F l hl k
  go false = cong (ahead true) (fst g) , refl , hl , snd g
    where g = find-right m fs ((i , true) ∷ ε) is _ (more-shut i true ε s e) q (kept i true cs) r hr (k - S)

------------------------------------------------------------------------
-- 4. The start holds CA25F's paths

winning-paths : (m : Nat) (ws : Keys m) (δ : Decisions) (ms : List (Marked A)) (es : List (End A)) → Fits m ws δ ms es → winning ms ≡ paths m ws δ es
winning-paths m ws δ []                              []       h = refl
winning-paths m ws δ []                              (_ ∷ _)  ()
winning-paths m ws δ (_ ∷ _)                         []       ()
winning-paths m ws δ (((r , won v) , (t , ss)) ∷ ms) (e ∷ es) (q , (_ , p) , h) =
  trans (cong ((r , v , ss) ∷_) (winning-paths m ws δ ms es h)) (trans (cong (λ ss → (r , v , ss) ∷ paths m ws δ es) p) (cong (λ e → paths m ws δ (e ∷ es)) q))
winning-paths m ws δ (((r , lost) , _) ∷ ms)         (e ∷ es) (q , _ , h)       = trans (winning-paths m ws δ ms es h) (cong (λ e → paths m ws δ (e ∷ es)) q)
winning-paths m ws δ (((r , halted) , _) ∷ ms)       (e ∷ es) (q , _ , h)       = trans (winning-paths m ws δ ms es h) (cong (λ e → paths m ws δ (e ∷ es)) q)

------------------------------------------------------------------------
-- 5. A whole history

module _ (m : Nat) (ws : Keys m) (f : Nat) (δ : Decisions) (t : Tree A) where

  -- What each session of this request keeps to, whatever was asked
  data Sound : Session A m → Set where
    sound : (fs : Bits m) (h : Held A m fs) → Marks m ws (shut δ) fs → Holds m fs ws (won-paths m ws f δ t) h → Sound (session ws δ fs h)

  opened-sound : Sound (opened m ws f δ t)
  opened-sound = sound fs _ (marks-right m ws (shut δ) n (agrees m ws δ n (tracks-start m ws δ)))
    (subst (λ cs → Holds m fs ws cs (seat m fs (ready (winning (from-index f δ n t))))) same-paths (seat-holds m fs ws (ready _)))
    where
    n = start m ws δ
    fs = first-open m ws n
    same-paths : winning (from-index f δ n t) ≡ won-paths m ws f δ t
    same-paths = winning-paths m ws δ _ (ends f δ t) (marked-fits m ws f δ n _ t (tracks-start m ws δ) (cong ladder (tracks-need m ws δ n (tracks-start m ws δ))))

  ask-sound : (s : Session A m) → Sound s → (k : Nat) → (fst (ask s k) ≡ selected m ws f δ t k) × Sound (snd (ask s k))
  ask-sound _ (sound fs h q g) k = fst r , sound fs _ q (snd r)
    where r = find-right m fs δ ws (shut δ) (λ _ → refl) q (won-paths m ws f δ t) h g k

  after-sound : (ks : List Nat) (s : Session A m) → Sound s → Sound (after ks s)
  after-sound []       s g = g
  after-sound (k ∷ ks) s g = after-sound ks _ (snd (ask-sound s g k))

  -- Any numbers first, and then any number: the fresh answer, also past the end
  as-fresh : (ks : List Nat) (k : Nat) → fst (ask (after ks (opened m ws f δ t)) k) ≡ selected m ws f δ t k
  as-fresh ks k = fst (ask-sound _ (after-sound ks _ opened-sound) k)

  answers-from : (s : Session A m) → Sound s → (ks : List Nat) → answers s ks ≡ map (selected m ws f δ t) ks
  answers-from s g []       = refl
  answers-from s g (k ∷ ks) = both-same (fst (ask-sound s g k)) (answers-from _ (snd (ask-sound s g k)) ks)
    where
    both-same : {a b : Maybe (Won m A)} {as bs : List (Maybe (Won m A))} → a ≡ b → as ≡ bs → a ∷ as ≡ b ∷ bs
    both-same refl refl = refl

  all-as-fresh : (ks : List Nat) → answers (opened m ws f δ t) ks ≡ map (selected m ws f δ t) ks
  all-as-fresh = answers-from _ opened-sound

  -- With coverage: the k-th row of the table that won
  from-table : Covers m ws δ t → (ks : List Nat) (k : Nat) → fst (ask (after ks (opened m ws f δ t)) k) ≡ successes m ws f δ t ! k
  from-table h ks k = trans (as-fresh ks k) (exact m ws f δ t h k)

------------------------------------------------------------------------
-- 6. The same number again changes nothing: no place is read, and no paths are looked at.
-- This is so for every index, also a wrong one.

find-again  : (m : Nat) (fs : Bits m) (ε : Decisions) (ws : Keys m) (t : Held A m fs) (k : Nat) → find m fs ε ws (snd (find m fs ε ws t k)) k ≡ find m fs ε ws t k
place-again : (m : Nat) (fs : Bits m) (ε : Decisions) (i : ID) (is : Keys m) (p : Place (Held A m fs)) (k : Nat)
            → find (suc m) (true , fs) ε (i , is) (snd (at-place m fs ε i is p k)) k ≡ at-place m fs ε i is p k
find-again zero    _            ε _        c          k = refl
find-again (suc m) (false , fs) ε (i , is) t          k = cong (λ (a , t) → ahead _ a , t) (find-again m fs ε is t k)
find-again (suc m) (true , fs)  ε (i , is) (unread c) k = place-again m fs ε i is (look m fs i (content c)) k
find-again (suc m) (true , fs)  ε (i , is) (read p)   k = place-again m fs ε i is p k
place-again {A} m fs ε i is (same s t) k = go (k < s) refl
  where
  go : (b : Bool) → (k < s) ≡ b → find (suc m) (true , fs) ε (i , is) (snd (in-same b m fs ε i is s t k)) k ≡ in-same b m fs ε i is s t k
  go true  e = trans (cong (λ b → in-same b m fs ε i is s (snd (find m fs ((i , false) ∷ ε) is t k)) k) e) (cong (onto-same false s) (find-again m fs ((i , false) ∷ ε) is t k))
  go false e = trans (cong (λ b → in-same b m fs ε i is s (snd (find m fs ((i , true) ∷ ε) is t (k - s))) k) e) (cong (onto-same true s) (find-again m fs ((i , true) ∷ ε) is t (k - s)))
place-again {A} m fs ε i is (split s l r) k = go (k < s) refl
  where
  go : (b : Bool) → (k < s) ≡ b → find (suc m) (true , fs) ε (i , is) (snd (in-split b m fs ε i is s l r k)) k ≡ in-split b m fs ε i is s l r k
  go true  e = trans (cong (λ b → in-split b m fs ε i is s (snd (find m fs ((i , false) ∷ ε) is l k)) r k) e) (cong (onto-left s r) (find-again m fs ((i , false) ∷ ε) is l k))
  go false e = trans (cong (λ b → in-split b m fs ε i is s l (snd (find m fs ((i , true) ∷ ε) is r (k - s))) k) e) (cong (onto-right s l) (find-again m fs ((i , true) ∷ ε) is r (k - s)))

ask-again : {m : Nat} (s : Session A m) (k : Nat) → ask (snd (ask s k)) k ≡ ask s k
ask-again {m = m} (session ws δ fs h) k = cong (λ (a , h) → a , session ws δ fs h) (find-again m fs δ ws h k)
