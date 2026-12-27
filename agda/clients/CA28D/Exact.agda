{-# OPTIONS --safe --cubical-compatible #-}

-- Step CA28D, the theorems: what the single pass gives is what CA26G's functions give, for any
-- stopped paths, any fuel and any sequence of increases. Only the last theorem, about CA24L's
-- table, needs coverage.
module CA28D.Exact where

open import Kics.Base
open import Kics.Bag using (each ; sym ; trans ; cong)
open import Kics.Runtime using (ID ; Tree ; Decisions ; ret ; fail ; choice ; decided)
open import CA11F.Work using (+-assoc)
open import CA14C.Program using (Keys ; map ; select)
open import CA19B.Plan using (Route)
open import CA20C.Ends using (End ; Kind ; won ; lost ; halted ; ends ; endsC ; step)
open import CA20C.Partition using (Covers)
open import CA21G.Position using (Place)
open import CA24L.Slice using (table)
open import CA26G.Update
open import CA26G.Exact using (further-stops ; new-table)
open import CA28D.Fused

private variable
  A B C : Set

private
  two : {xs xs′ ys ys′ : List A} → xs ≡ xs′ → ys ≡ ys′ → xs ++ ys ≡ xs′ ++ ys′
  two refl refl = refl

  nil : (xs : List A) → xs ++ [] ≡ xs
  nil []       = refl
  nil (x ∷ xs) = cong (x ∷_) (nil xs)

  map-++ : (g : A → B) (xs ys : List A) → map g (xs ++ ys) ≡ map g xs ++ map g ys
  map-++ g []       ys = refl
  map-++ g (x ∷ xs) ys = cong (g x ∷_) (map-++ g xs ys)

  select-++ : (p : A → Bool) (xs ys : List A) → select p (xs ++ ys) ≡ select p xs ++ select p ys
  select-++ p []       ys = refl
  select-++ p (x ∷ xs) ys with p x
  ... | true  = cong (x ∷_) (select-++ p xs ys)
  ... | false = select-++ p xs ys

  -- A prefix doesn't change how a path ends.
  select-behind : (want : Kind A → Bool) (r : Route) (es : List (End A)) → select (λ e → want (snd e)) (map (behind r) es) ≡ map (behind r) (select (λ e → want (snd e)) es)
  select-behind want r []       = refl
  select-behind want r (e ∷ es) with want (snd e)
  ... | true  = cong (behind r e ∷_) (select-behind want r es)
  ... | false = select-behind want r es

  -- The same choice, made on the ends of a draw
  select-draw : (want : Kind A → Bool) (i : ID) (ls rs : List (End A)) → select (λ e → want (snd e)) (map (step i false) ls ++ map (step i true) rs)
              ≡ map (behind ((i , false) ∷ [])) (select (λ e → want (snd e)) ls) ++ map (behind ((i , true) ∷ [])) (select (λ e → want (snd e)) rs)
  select-draw want i ls rs = trans (select-++ _ (map (step i false) ls) _) (two (select-behind want ((i , false) ∷ []) ls) (select-behind want ((i , true) ∷ []) rs))

------------------------------------------------------------------------
-- 1. A reading takes some events, and changes each on its own. Three readings are used: the
-- finished paths, the paths kept, and all ends with their order.

record Reading (A B : Set) : Set where
  field
    read       : List (Event A) → List B
    put        : Route → B → B
    read-++    : (es fs : List (Event A)) → read (es ++ fs) ≡ read es ++ read fs
    read-under : (r : Route) (es : List (Event A)) → read (map (under r) es) ≡ map (put r) (read es)
    read-none  : read [] ≡ []

  -- A reading of all paths is the reading of each, with its own route in front.
  read-all : (g : Nat) (ss : List (Stop A)) → read (all-onward g ss) ≡ each ss λ s → map (put (route s)) (read (onward g s))
  read-all g []       = read-none
  read-all g (s ∷ ss) = trans (read-++ (map (under (route s)) (onward g s)) _) (two (read-under (route s) (onward g s)) (read-all g ss))

  read-draw : (i : ID) (ls rs : List (Event A)) → read (map (under ((i , false) ∷ [])) ls ++ map (under ((i , true) ∷ [])) rs)
            ≡ map (put ((i , false) ∷ [])) (read ls) ++ map (put ((i , true) ∷ [])) (read rs)
  read-draw i ls rs = trans (read-++ (map (under ((i , false) ∷ [])) ls) _) (two (read-under ((i , false) ∷ []) ls) (read-under ((i , true) ∷ []) rs))
open Reading

private
  done-++ : (es fs : List (Event A)) → done (es ++ fs) ≡ done es ++ done fs
  done-++ []                  fs = refl
  done-++ (finished r v ∷ es) fs = cong (_ ∷_) (done-++ es fs)
  done-++ (stopped _ ∷ es)    fs = done-++ es fs

  done-under : (r : Route) (es : List (Event A)) → done (map (under r) es) ≡ map (behind r) (done es)
  done-under r []                   = refl
  done-under r (finished r′ v ∷ es) = cong (_ ∷_) (done-under r es)
  done-under r (stopped _ ∷ es)     = done-under r es

  still-++ : (es fs : List (Event A)) → still (es ++ fs) ≡ still es ++ still fs
  still-++ []                  fs = refl
  still-++ (finished _ _ ∷ es) fs = still-++ es fs
  still-++ (stopped s ∷ es)    fs = cong (s ∷_) (still-++ es fs)

  still-under : (r : Route) (es : List (Event A)) → still (map (under r) es) ≡ map (below r) (still es)
  still-under r []                  = refl
  still-under r (finished _ _ ∷ es) = still-under r es
  still-under r (stopped s ∷ es)    = cong (below r s ∷_) (still-under r es)

end-of : Event A → End A
end-of (finished r v) = r , kind-of v
end-of (stopped s)    = rerouted s

private
  ends-under : (r : Route) (es : List (Event A)) → map end-of (map (under r) es) ≡ map (behind r) (map end-of es)
  ends-under r []                   = refl
  ends-under r (finished r′ v ∷ es) = cong (_ ∷_) (ends-under r es)
  ends-under r (stopped _ ∷ es)     = cong (_ ∷_) (ends-under r es)

done-reading : Reading A (End A)
done-reading = record { read = done ; put = behind ; read-++ = done-++ ; read-under = done-under ; read-none = refl }

still-reading : Reading A (Stop A)
still-reading = record { read = still ; put = below ; read-++ = still-++ ; read-under = still-under ; read-none = refl }

ends-reading : Reading A (End A)
ends-reading = record { read = map end-of ; put = behind ; read-++ = map-++ end-of ; read-under = ends-under ; read-none = refl }

------------------------------------------------------------------------
-- 2. One pass over a tree, against the landed passes `ends` and `stops`

done-ends : (g : Nat) (δ : Decisions) (t : Tree A) → done (events g δ t) ≡ select (λ e → settled (snd e)) (ends g δ t)
done-endsC : (c : Maybe Bool) (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → done (eventsC c g δ i l r) ≡ select (λ e → settled (snd e)) (endsC c g δ i l r)
done-ends g δ (ret v)        = refl
done-ends g δ fail           = refl
done-ends g δ (choice i l r) = done-endsC (decided i δ) g δ i l r
done-endsC (just false) g       δ i l r = done-ends g δ l
done-endsC (just true)  g       δ i l r = done-ends g δ r
done-endsC nothing      zero    δ i l r = refl
done-endsC nothing      (suc g) δ i l r = trans (read-draw done-reading i (events g _ l) (events g _ r))
  (trans (two (cong (map _) (done-ends g _ l)) (cong (map _) (done-ends g _ r))) (sym (select-draw settled i (ends g _ l) (ends g _ r))))

still-stops : (g : Nat) (δ : Decisions) (t : Tree A) → still (events g δ t) ≡ stops g δ t
still-stopsC : (c : Maybe Bool) (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → still (eventsC c g δ i l r) ≡ stopsC c g δ i l r
still-stops g δ (ret v)        = refl
still-stops g δ fail           = refl
still-stops g δ (choice i l r) = still-stopsC (decided i δ) g δ i l r
still-stopsC (just false) g       δ i l r = still-stops g δ l
still-stopsC (just true)  g       δ i l r = still-stops g δ r
still-stopsC nothing      zero    δ i l r = refl
still-stopsC nothing      (suc g) δ i l r = trans (read-draw still-reading i (events g _ l) (events g _ r))
  (two (cong (map _) (still-stops g _ l)) (cong (map _) (still-stops g _ r)))

all-ends : (g : Nat) (δ : Decisions) (t : Tree A) → map end-of (events g δ t) ≡ ends g δ t
all-endsC : (c : Maybe Bool) (g : Nat) (δ : Decisions) (i : ID) (l r : Tree A) → map end-of (eventsC c g δ i l r) ≡ endsC c g δ i l r
all-ends g δ (ret v)        = refl
all-ends g δ fail           = refl
all-ends g δ (choice i l r) = all-endsC (decided i δ) g δ i l r
all-endsC (just false) g       δ i l r = all-ends g δ l
all-endsC (just true)  g       δ i l r = all-ends g δ r
all-endsC nothing      zero    δ i l r = refl
all-endsC nothing      (suc g) δ i l r = trans (read-draw ends-reading i (events g _ l) (events g _ r))
  (two (cong (map _) (all-ends g _ l)) (cong (map _) (all-ends g _ r)))

------------------------------------------------------------------------
-- 3. The projections, for any list of stopped paths

private
  each-same : (g h : A → List B) → ((x : A) → g x ≡ h x) → (xs : List A) → each xs g ≡ each xs h
  each-same g h e []       = refl
  each-same g h e (x ∷ xs) = two (e x) (each-same g h e xs)

  everything : (xs : List A) → select (λ _ → true) xs ≡ xs
  everything []       = refl
  everything (x ∷ xs) = cong (x ∷_) (everything xs)

new-is : (g : Nat) (ss : List (Stop A)) → new (news g ss) ≡ new-ends settled g ss
new-is g ss = trans (read-all done-reading g ss) (each-same _ _ (λ s → cong (map (behind (route s))) (done-endsC nothing g (given s) (key s) (left s) (right s))) ss)

kept-is : (g : Nat) (ss : List (Stop A)) → kept (news g ss) ≡ further g ss
kept-is g ss = trans (read-all still-reading g ss) (each-same _ _ (λ s → cong (map (below (route s))) (still-stopsC nothing g (given s) (key s) (left s) (right s))) ss)

-- Nothing is lost between the two lists, and the single list has the order of the paths.
events-are : (g : Nat) (ss : List (Stop A)) → map end-of (all-onward g ss) ≡ new-ends (λ _ → true) g ss
events-are g ss = trans (read-all ends-reading g ss) (each-same _ _ (λ s → cong (map (behind (route s))) (trans (all-endsC nothing g (given s) (key s) (left s) (right s)) (sym (everything _)))) ss)

-- The routes that only got longer are those of the paths that are kept.
private
  halted-events : (es : List (Event A)) → map rerouted (still es) ≡ select (λ e → out-of-fuel (snd e)) (map end-of es)
  halted-events []                         = refl
  halted-events (finished _ (just _) ∷ es) = halted-events es
  halted-events (finished _ nothing ∷ es)  = halted-events es
  halted-events (stopped s ∷ es)           = cong (rerouted s ∷_) (halted-events es)

  select-each : (want : Kind A → Bool) (g : Nat) (ss : List (Stop A)) → select (λ e → want (snd e)) (new-ends (λ _ → true) g ss) ≡ new-ends want g ss
  select-each want g []       = refl
  select-each want g (s ∷ ss) = trans (select-++ _ (map (behind (route s)) (select (λ _ → true) its)) _)
    (two (trans (select-behind want (route s) (select (λ _ → true) its)) (cong (λ es → map (behind (route s)) (select (λ e → want (snd e)) es)) (everything its))) (select-each want g ss))
    where its = endsC nothing g (given s) (key s) (left s) (right s)

rerouted-is : (g : Nat) (ss : List (Stop A)) → map rerouted (kept (news g ss)) ≡ new-ends out-of-fuel g ss
rerouted-is g ss = trans (halted-events (all-onward g ss)) (trans (cong (select _) (events-are g ss)) (select-each out-of-fuel g ss))

module _ (m : Nat) (ws : Keys m) (δ : Decisions) where

  new-rows-are : (g : Nat) (ss : List (Stop A)) → new-rows m ws δ (news g ss) ≡ updates m ws δ g ss
  new-rows-are g ss = cong (rows-of m ws δ) (new-is g ss)

  route-only-is : (g : Nat) (ss : List (Stop A)) → route-only m ws δ (news g ss) ≡ longer m ws δ g ss
  route-only-is g ss = cong (rows-of m ws δ) (rerouted-is g ss)

------------------------------------------------------------------------
-- 4. A sequence of increases

-- No new unit: nothing is new, and what is kept is the same list.
unchanged : (ss : List (Stop A)) → news 0 ss ≡ news-of [] ss
unchanged []       = refl
unchanged (s ∷ ss) = trans (cong (with-stop (below (route s) (stop [] (given s) (key s) (left s) (right s)))) (unchanged ss)) (cong (λ r → news-of [] (stop r (given s) (key s) (left s) (right s) ∷ ss)) (nil (route s)))
  where
  with-stop : Stop _ → News _ → News _
  with-stop s n = news-of (new n) (s ∷ kept n)

-- CA26G's way: two passes for each increase
landed : List Nat → List (Stop A) → List (News A)
landed []       ss = []
landed (g ∷ gs) ss = news-of (new-ends settled g ss) (further g ss) ∷ landed gs (further g ss)

private
  both-fields : {es es′ : List (End A)} {ss ss′ : List (Stop A)} → es ≡ es′ → ss ≡ ss′ → news-of es ss ≡ news-of es′ ss′
  both-fields refl refl = refl

  next : {n n′ : News A} {ns ns′ : List (News A)} → n ≡ n′ → ns ≡ ns′ → _≡_ {A = List (News A)} (n ∷ ns) (n′ ∷ ns′)
  next refl refl = refl

sequence-is : (gs : List Nat) (ss : List (Stop A)) → sequence gs ss ≡ landed gs ss
sequence-is []       ss = refl
sequence-is (g ∷ gs) ss = next (both-fields (new-is g ss) (kept-is g ss)) (trans (cong (sequence gs) (kept-is g ss)) (sequence-is gs (further g ss)))

-- The same for the rows: results and longer routes of each increase, apart, by CA26G's own names
landed-rows : (m : Nat) → Keys m → Decisions → List Nat → List (Stop A) → List (List (Change A) × List (Change A))
landed-rows m ws δ []       ss = []
landed-rows m ws δ (g ∷ gs) ss = (updates m ws δ g ss , longer m ws δ g ss) ∷ landed-rows m ws δ gs (further g ss)

sequence-rows : (m : Nat) (ws : Keys m) (δ : Decisions) (gs : List Nat) (ss : List (Stop A)) → map (λ n → new-rows m ws δ n , route-only m ws δ n) (sequence gs ss) ≡ landed-rows m ws δ gs ss
sequence-rows m ws δ []       ss = refl
sequence-rows {A} m ws δ (g ∷ gs) ss = pair (new-rows-are m ws δ g ss) (route-only-is m ws δ g ss) (trans (cong (λ s → map _ (sequence gs s)) (kept-is g ss)) (sequence-rows m ws δ gs (further g ss)))
  where
  pair : {a a′ b b′ : List (Change A)} {cs cs′ : List (List (Change A) × List (Change A))} → a ≡ a′ → b ≡ b′ → cs ≡ cs′ → _≡_ {A = List (List (Change A) × List (Change A))} ((a , b) ∷ cs) ((a′ , b′) ∷ cs′)
  pair refl refl refl = refl

-- And against the root: before each increase, the stopped paths are found anew with all the fuel so far.
fresh : Nat → Decisions → Tree A → List Nat → List (News A)
fresh f δ t []       = []
fresh f δ t (g ∷ gs) = news-of (new-ends settled g (stops f δ t)) (stops (f + g) δ t) ∷ fresh (f + g) δ t gs

sequence-fresh : (gs : List Nat) (f : Nat) (δ : Decisions) (t : Tree A) → sequence gs (stops f δ t) ≡ fresh f δ t gs
sequence-fresh []       f δ t = refl
sequence-fresh (g ∷ gs) f δ t = next (both-fields (new-is g (stops f δ t)) all) (trans (cong (sequence gs) all) (sequence-fresh gs (f + g) δ t))
  where all = trans (kept-is g (stops f δ t)) (further-stops f g δ t)

------------------------------------------------------------------------
-- 5. A caller who has CA24L's table puts in the changes of each increase, and has the table for
-- all the fuel. This needs coverage.

total : List Nat → Nat
total []       = 0
total (g ∷ gs) = g + total gs

put-in : (m : Nat) → Keys m → Decisions → List (News A) → List (Place m A) → List (Place m A)
put-in m ws δ []       ps = ps
put-in m ws δ (n ∷ ns) ps = put-in m ws δ ns (patched (new-rows m ws δ n ++ route-only m ws δ n) 0 ps)

tables : (m : Nat) (ws : Keys m) (δ : Decisions) (t : Tree A) → Covers m ws δ t → (gs : List Nat) (f : Nat)
       → put-in m ws δ (sequence gs (stops f δ t)) (table m ws f δ t) ≡ table m ws (f + total gs) δ t
tables m ws δ t h []       f = cong (λ f → table m ws f δ t) (sym (plus-zero f))
  where
  plus-zero : (n : Nat) → n + 0 ≡ n
  plus-zero zero    = refl
  plus-zero (suc n) = cong suc (plus-zero n)
tables m ws δ t h (g ∷ gs) f = trans (cong (λ s → put-in m ws δ (sequence gs s) after) (trans (kept-is g S) (further-stops f g δ t)))
  (trans (cong (put-in m ws δ (sequence gs (stops (f + g) δ t))) (trans (cong (λ us → patched us 0 (table m ws f δ t)) (two (new-rows-are m ws δ g S) (route-only-is m ws δ g S))) (new-table m ws f g δ t h)))
  (trans (tables m ws δ t h gs (f + g)) (cong (λ f → table m ws f δ t) (+-assoc f g (total gs)))))
  where
  S = stops f δ t
  after = patched (new-rows m ws δ (news g S) ++ route-only m ws δ (news g S)) 0 (table m ws f δ t)
