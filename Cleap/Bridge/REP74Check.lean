import Cleap.Bridge.REP61Tight

/-!
# Cleap.Bridge.REP74Check: a check that no table lacks a word (step REP74)

doc/TASK-LEAN-AFTER-867.md. Letters are numbers, words are lists. Leaving out one letter of the absent word gives a tight
table, a *face*. The check has two parts, both made for the kernel.

* **Which faces fit.** `sift` goes through all lists of faces. A list may be left out only for a `Hint`: two words, one in
  each of two faces, that give the same word without some letter. A `Plan` holds the lists that are left.
* **`Case.ok`: the words with all letters of the absent word.** Each demand that is taken and each chosen word has a bit,
  so a state of the search is one number (`Bit`, `Entry`). A step asks one demand (`Clause`): one of a few words must be
  there. The certificate says only which demands to ask (`sweep`). All cases with the same absent word share a `Book`.

That a demand of the absent word has *at most* two words is never used. The proofs are in `Cleap.Bridge.REP74Sound`. The
certificates come from `Cleap.Bridge.REP74Find`, which nothing here trusts.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent

/-! ## Words -/

/-- A word: letters are numbers. -/
abbrev Word := List Nat

/-- Equality, as the kernel likes it. -/
def same : Word → Word → Bool
  | [], [] => true
  | x :: xs, y :: ys => bif Nat.beq x y then same xs ys else false
  | _, _ => false

def has (x : Nat) : Word → Bool
  | [] => false
  | y :: ys => bif Nat.beq x y then true else has x ys

/-- The word without `m`. -/
def era (m : Nat) : Word → Word
  | [] => []
  | x :: xs => bif Nat.beq x m then era m xs else x :: era m xs

/-- `m` put in at every place. -/
def puts (m : Nat) : Word → List Word
  | [] => [[m]]
  | x :: xs => (m :: x :: xs) :: (puts m xs).map (x :: ·)

def nth {β : Type} (d : β) : List β → Nat → β
  | [], _ => d
  | x :: _, 0 => x
  | _ :: xs, n + 1 => nth d xs n

/-- The letters renamed: `i` to the letter at place `i` of `q`. -/
def ren (q : Word) (w : Word) : Word := w.map (nth 0 q)

/-- Different letters up to `n`, and not `c`. -/
def fine (n c : Nat) : Word → Bool
  | [] => true
  | x :: xs => Nat.ble x n && !Nat.beq x c && !has x xs && fine n c xs

/-- Some letter of `is` other than `m` is missing in `p`. -/
def lacks (m : Nat) (p : Word) : Word → Bool
  | [] => false
  | i :: is => (!Nat.beq i m && !has i p) || lacks m p is

/-! ## Stores -/

/-- A list as a tree: even places to the left, odd places to the right. -/
inductive Tree (β : Type) where
  | leaf (x : β)
  | two (l r : Tree β)

def Tree.at {β : Type} : Tree β → Nat → β
  | .leaf x, _ => x
  | .two l r, n => bif Nat.beq (n % 2) 0 then l.at (n / 2) else r.at (n / 2)

def Tree.all {β : Type} (p : β → Bool) : Tree β → Bool
  | .leaf x => p x
  | .two l r => l.all p && r.all p

/-- What a word with all letters of the absent word takes: `bits` of demands, `conf` as a number, and `own`, a bit of its
own, with the number `bit`. -/
structure Entry where
  conf : Nat
  own : Nat
  bits : List Nat
  bit : Nat

/-- Entries by word: first letter, what is known of the word that ends here, the words that go on, the other first
letters. -/
inductive Trie where
  | no
  | alt (x : Nat) (here : Option Entry) (down next : Trie)

def Trie.find : Trie → Word → Option Entry
  | .no, _ => none
  | .alt _ _ _ _, [] => none
  | .alt y h d n, x :: xs => bif Nat.beq x y then (match xs with | [] => h | z :: zs => d.find (z :: zs)) else n.find (x :: xs)

/-- `p` holds for each entry with its word. `path` is the start of the word, backwards. -/
def Trie.all (p : Word → Entry → Bool) (path : Word) : Trie → Bool
  | .no => true
  | .alt x h d n => (match h with | none => true | some e => p (path.reverse ++ [x]) e) && d.all p (x :: path) && n.all p path

/-! ## Faces -/

/-- A table by its number, and the order of the letters. -/
structure Face where
  table : Nat
  order : Word
deriving DecidableEq

/-- All faces without the letter `j`, for `t` tables: `n` is put in among the other letters. -/
def choices (t n j : Nat) : List Face :=
  (puts n (era j (List.range n))).flatMap fun q => (List.range t).map fun b => ⟨b, q⟩

section
variable (ts : List (Tree Word)) (n : Nat)

/-- The word number `i` of a face. -/
def Face.at (f : Face) (i : Nat) : Word := ren f.order ((nth (.leaf []) ts f.table).at i)

/-- The word number `i` of the face number `k`. If there is no such face, the empty word. -/
def look : List Face → Nat → Nat → Word
  | [], _, _ => []
  | f :: _, 0, i => f.at ts i
  | _ :: fs, k + 1, i => look fs k i

/-- Which words of which faces clash, and in which letter. -/
structure Hint where
  letter : Nat
  face : Nat
  word : Nat
  face' : Nat
  word' : Nat

/-- Two words of the faces `fs` that cannot be together, when the absent word has the letters `inside`. -/
def Hint.ok (inside : Word) (fs : List Face) (h : Hint) : Bool :=
  Nat.ble h.letter n && (fun p q => !same p q && same (era h.letter p) (era h.letter q) && lacks h.letter p inside)
    (look ts fs h.face h.word) (look ts fs h.face' h.word')

/-- What is left of a list of faces when those with a clash are left out. -/
def sift (inside : Word) : List (List Face) → List (Option Hint) → List (List Face)
  | [], _ => []
  | fs :: r, [] => fs :: sift inside r []
  | fs :: r, none :: hs => fs :: sift inside r hs
  | fs :: r, some h :: hs => bif h.ok ts n inside fs then sift inside r hs else fs :: sift inside r hs

/-! ## All lists of faces that fit -/

/-- The face without the first letter of the absent word, in normal order. -/
def base (a : Nat) : Face := ⟨a, List.range n⟩

def first : List Face → Nat
  | [] => 0
  | f :: _ => f.table

def sameFaces : List Face → List Face → Bool
  | [], [] => true
  | f :: fs, g :: gs => Nat.beq f.table g.table && same f.order g.order && sameFaces fs gs
  | _, _ => false

def sameLists : List (List Face) → List (List Face) → Bool
  | [], [] => true
  | f :: fs, g :: gs => sameFaces f g && sameLists fs gs
  | _, _ => false

/-- The lists of faces that fit, for each set of letters, and for the others two words that clash. `near a j`: for the
table `a` in front the faces without `j`. `two j k`, `three j k m`: with the faces without these letters. -/
structure Plan where
  near : List (List (List Face))
  two : List (List (List (List Face)))
  three : List (List (List (List (List Face))))
  nearHints : List (List (List (Option Hint)))
  twoHints : List (List (List (Option Hint)))
  threeHints : List (List (List (List (Option Hint))))
  fourHints : List (List (List (List (List (Option Hint)))))

variable (p : Plan)

def Plan.near' (a j : Nat) : List Face := nth [] (nth [] p.near a) j
def Plan.two' (j k : Nat) : List (List Face) := nth [] (nth [] p.two j) k
def Plan.three' (j k m : Nat) : List (List Face) := nth [] (nth [] (nth [] p.three j) k) m

/-- Each list with one more face, without `m`. -/
def Plan.more (l : List (List Face)) (m : Nat) : List (List Face) :=
  l.flatMap fun fs => (p.near' (first fs) m).map fun g => fs ++ [g]

/-- Letters above `j`. -/
def above (j : Nat) : List Nat := (List.range n).filter (Nat.blt j)

def Plan.nearOk : Bool :=
  (List.range ts.length).all fun a => (List.range n).all fun j =>
    sameLists (sift ts n [n, j] ((choices ts.length n j).map fun f => [base n a, f]) (nth [] (nth [] p.nearHints a) j))
      ((p.near' a j).map fun f => [base n a, f])

/-- The lists with the faces without the first letter and without `j`. -/
def Plan.one (j : Nat) : List (List Face) :=
  (List.range ts.length).flatMap fun a => (p.near' a j).map fun f => [base n a, f]

def Plan.twoOk : Bool :=
  (List.range n).all fun j => (above n j).all fun k =>
    sameLists (sift ts n [n, j, k] (p.more (p.one ts n j) k) (nth [] (nth [] p.twoHints j) k)) (p.two' j k)

def Plan.threeOk : Bool :=
  (List.range n).all fun j => (above n j).all fun k => (above n k).all fun m =>
    sameLists (sift ts n [n, j, k, m] (p.more (p.two' j k) m) (nth [] (nth [] (nth [] p.threeHints j) k) m)) (p.three' j k m)

/-- With four letters besides the first nothing fits. -/
def Plan.fourOk : Bool :=
  (List.range n).all fun j => (above n j).all fun k => (above n k).all fun m => (above n m).all fun l =>
    sameLists (sift ts n [n, j, k, m, l] (p.more (p.three' j k m) l)
      (nth [] (nth [] (nth [] (nth [] p.fourHints j) k) m) l)) []

/-! ## The bits -/

/-- What a bit says when it is set. -/
inductive Bit where
  /-- the demand has its word: one that gives `rest` without `letter` -/
  | full (letter : Nat) (rest : Word)
  /-- the word is chosen -/
  | here (v : Word)
  /-- the word is not there -/
  | out (v : Word)

/-- A demand: one of the words that give `rest` without `letter` must be there, and if `but` is given, one other than
`but`. `kids` are those with all letters of the absent word, by `conf` and `own`. `out` says that the other one isn't
there. -/
structure Clause where
  letter : Nat
  rest : Word
  but : Option Word
  out : Nat
  kids : List (Nat × Nat)

/-- What all cases with the same absent word share. -/
structure Book where
  bits : Tree Bit
  entries : Trie
  clauses : Tree Clause
  /-- starts from which no state is left, with the clauses to ask -/
  starts : Tree (Nat × List Nat)

/-- How the faces set a bit: with the word at `face`, `word`. For a word that is not there, `letter` says why. -/
structure Claim where
  bit : Nat
  letter : Nat
  face : Nat
  word : Nat

/-- One case: what the faces say, and the number of the start that they give. -/
structure Case where
  claims : List Claim
  start : Nat

variable (inside w : Word)

/-- `p` lacks a letter of `is`. -/
def misses (p : Word) : Word → Bool
  | [] => false
  | i :: is => !has i p || misses p is

/-- Two words cannot be a demand's only word if the absent word has the same demand. -/
def bitOk : Bit → Bool
  | .full c u => Nat.ble c n && !same u (era c w)
  | _ => true

def setBits : List Nat → Nat
  | [] => 0
  | b :: bs => Nat.lor (2 ^ b) (setBits bs)

def serves (v : Word) : Bit → Bool
  | .full c u => same (era c v) u
  | _ => false

def isHere (v : Word) : Bit → Bool
  | .here x => same v x
  | _ => false

def isOut (v : Word) : Bit → Bool
  | .out x => same v x
  | _ => false

def allServe (bits : Tree Bit) (v : Word) : List Nat → Bool
  | [] => true
  | b :: bs => serves v (bits.at b) && allServe bits v bs

def entryOk (bits : Tree Bit) (v : Word) (e : Entry) : Bool :=
  !misses v inside && Nat.beq e.conf (setBits e.bits) && allServe bits v e.bits && Nat.beq e.own (2 ^ e.bit) &&
    isHere v (bits.at e.bit)

/-- The words that do not count: the absent one and `but`. -/
def skip (but : Option Word) (v : Word) : Bool :=
  same v w || match but with | none => false | some p => same v p

/-- Each of the words is absent, or `but`, or the word of the bit `out`, or one of the `kids`. -/
def covers (bits : Tree Bit) (t : Trie) (but : Option Word) (out : Nat) : List Word → List (Nat × Nat) → Bool
  | [], _ => true
  | v :: vs, kids =>
    bif skip w but v then covers bits t but out vs kids else
    match t.find v with
    | none => !Nat.beq out 0 && isOut v (bits.at out) && covers bits t but out vs kids
    | some e => match kids with
      | [] => false
      | k :: kids => Nat.beq k.1 e.conf && Nat.beq k.2 e.own && covers bits t but out vs kids

def clauseOk (bits : Tree Bit) (t : Trie) (c : Clause) : Bool :=
  Nat.ble c.letter n && fine n c.letter c.rest && (match c.but with | none => true | some _ => same c.rest (era c.letter w)) &&
    covers w bits t c.but c.out (c.rest :: puts c.letter c.rest) c.kids

/-- The states after the choice of one of the `kids` in the state `s`, put before `gs`. A state is the set of the bits
that are taken. A word that is there already may not be a choice. -/
def branch (s : Nat) : List (Nat × Nat) → List Nat → Option (List Nat)
  | [], gs => some gs
  | k :: ks, gs =>
    bif Nat.beq (Nat.land k.1 s) 0 then branch s ks (Nat.lor k.2 (Nat.lor k.1 s) :: gs)
    else bif Nat.beq (Nat.land k.2 s) 0 then branch s ks gs else none

/-- Ask one clause in the state `s`. -/
def ask (c : Clause) (s : Nat) (gs : List Nat) : Option (List Nat) :=
  bif Nat.testBit s c.out || Nat.beq c.out 0 then branch s c.kids gs else none

/-- Each step asks one clause in the first state. In the end no state may be left. -/
def sweep (cs : Tree Clause) : List Nat → List Nat → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: is, s :: gs => match ask (cs.at i) s gs with
    | none => false
    | some gs => sweep cs is gs

/-- The check of what the cases share. -/
def Book.ok (b : Book) : Bool :=
  b.bits.all (bitOk n w) && b.entries.all (entryOk inside b.bits) [] && b.clauses.all (clauseOk n w b.bits b.entries) &&
    b.starts.all fun x => sweep b.clauses x.2 [x.1]

/-! ## One case -/

variable (fs : List Face)

def claimOk (bits : Tree Bit) (c : Claim) : Bool :=
  match bits.at c.bit with
  | .full m u => (fun x => same (era m x) u && misses x inside) (look ts fs c.face c.word)
  | .out v => (fun x => Nat.ble c.letter n && !same v x && same (era c.letter v) (era c.letter x) &&
      !same (era c.letter v) (era c.letter w)) (look ts fs c.face c.word)
  | .here _ => false

def claimsOk (bits : Tree Bit) : List Claim → Bool
  | [] => true
  | c :: cs => claimOk ts n inside w fs bits c && claimsOk bits cs

/-- **The check of one case**: with the faces `fs` there is no table without `w`. -/
def Case.ok (b : Book) (c : Case) : Bool :=
  claimsOk ts n inside w fs b.bits c.claims && Nat.beq (setBits (c.claims.map (·.bit))) (b.starts.at c.start).1

/-- All cases, one for each list of faces. -/
def allOk (b : Book) : List (List Face) → List Case → Bool
  | [], _ => true
  | _ :: _, [] => false
  | fs :: l, c :: cs => c.ok ts n inside w fs b && allOk b l cs

end

end Cleap.Trace.Obs.FieldsEnv.Absent
