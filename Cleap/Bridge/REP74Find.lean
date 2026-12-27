import Cleap.Bridge.REP74Check
import Std.Data.HashMap
import Lean.Elab.Term

/-!
# Cleap.Bridge.REP74Find: the search for the certificates of step REP74 (step REP74)

doc/TASK-LEAN-AFTER-867.md. Plain functions that run when a test is compiled. Nothing is proved about them: the kernel
checks what they find with `Cleap.Bridge.REP74Check`. So the certificates need not be stored in the repository.

* `seeds`, `table`: the six normal tight tables for six letters. A few words of each force all others. `scripts/rep74/check.py`
  finds the same six without these words.
* `plan`: the lists of faces that fit, and two words that clash for each of the others.
* `refute`, `solve`, `certify`: the search for a word that must be there and cannot, as a certificate. One letter that isn't
  in the absent word is left out of all words, so cases that differ only there share their refutation.
* `trees%`, `plan%`, `certs%`: the terms for the tests.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Absent.Find

/-! ## Words and demands -/

/-- All words over `xs` with at most `n` letters, without repetition. -/
def wordsOf (xs : List Nat) : Nat → List Word
  | 0 => [[]]
  | n + 1 => [] :: xs.flatMap fun x => (wordsOf (era x xs) n).map (x :: ·)

/-- A word as a number. -/
def code (w : Word) : Nat := w.foldl (fun n x => 8 * n + x + 1) 0

/-- Words and demands with numbers. A demand is a letter and the word that is left without it. -/
structure Index where
  letters : Nat
  words : Array Word
  /-- the number of a word. The table behind it is no field, since the lemmas on a structure with a hash table would need
  the axiom of choice. -/
  num : Word → Nat
  /-- the demands that a word serves, by letter -/
  serves : Array (Array Nat)
  demands : Array (Nat × Word)
  /-- the words that serve a demand -/
  servers : Array (Array Nat)

def Index.make (n : Nat) : Index := Id.run do
  let words := (wordsOf (List.range n) n).toArray
  let mut ids : Std.HashMap Nat Nat := {}
  for h : i in [0:words.size] do ids := ids.insert (code words[i]) i
  let mut dem : Std.HashMap Nat Nat := {}
  let mut demands := #[]
  let mut servers : Array (Array Nat) := #[]
  let mut serves := #[]
  for h : i in [0:words.size] do
    let w := words[i]
    let mut ds := #[]
    for c in [0:n] do
      let u := era c w
      let key := 8 * code u + c
      match dem[key]? with
      | some d =>
        ds := ds.push d
        servers := servers.modify d (·.push i)
      | none =>
        dem := dem.insert key demands.size
        ds := ds.push demands.size
        demands := demands.push (c, u)
        servers := servers.push #[i]
    serves := serves.push ds
  return ⟨n, words, fun w => ids.getD (code w) 0, serves, demands, servers⟩

/-- A state of the search. `need`: how many words a demand still wants. `free`: how many words are left for it. -/
structure St where
  need : Array Nat
  live : Array Bool
  free : Array Nat
  /-- the chosen words of a demand, with the places where they are kept -/
  got : Array (List (Nat × Nat × Nat))
deriving Inhabited

variable (ix : Index)

/-- The word `v` isn't left any more. -/
def drop (s : St) (v : Nat) : St :=
  if s.live[v]! then
    { s with live := s.live.set! v false, free := ix.serves[v]!.foldl (fun f d => f.modify d (· - 1)) s.free }
  else s

/-- Choose the word `v`, kept at `k`, `n`. The demands `many` stay open for more words. -/
def take (many : Array Nat) (s : St) (v k n : Nat) : St :=
  let ds := ix.serves[v]!
  let s := drop ix s v
  let ⟨need, live, free, got⟩ := s
  let s := ⟨ds.foldl (fun a d => a.modify d (· - 1)) need, live, free, ds.foldl (fun a d => a.modify d ((v, k, n) :: ·)) got⟩
  ds.foldl (fun s d => if s.need[d]! == 0 && !many.contains d then ix.servers[d]!.foldl (drop ix) s else s) s

/-- The most urgent demand among `ds`. -/
def urgent (s : St) (ds : Array Nat) : Nat × Int := Id.run do
  let mut best := 0
  let mut slack : Int := 100
  for d in ds do
    let n := s.need[d]!
    if n > 0 then
      let k : Int := (s.free[d]! : Int) - n
      if k < slack then
        best := d
        slack := k
        if k < 0 then return (best, slack)
  return (best, slack)

/-- Fill in what is forced, from the words `known`. The search is over when no demand is open. -/
def complete (fuel : Nat) (s : St) (sel : List Nat) (all : Array Nat) : List Nat :=
  match fuel with
  | 0 => sel
  | fuel + 1 =>
    let (d, k) := urgent s all
    if k != 0 then sel else
    match ix.servers[d]!.toList.filter (s.live[·]!) with
    | [] => sel
    | v :: _ => complete fuel (take ix #[] s v 0 0) (v :: sel) all

/-- Nothing is chosen. -/
def start : St := ⟨Array.replicate ix.demands.size 1, Array.replicate ix.words.size true, ix.servers.map (·.size),
  Array.replicate ix.demands.size []⟩

/-- For each of the six tables a few words that force the others. -/
def seeds : List (List Word) :=
  [[[2, 1, 3, 4, 0], [5, 3, 4, 2, 0], [4, 3, 2, 1, 5], [4, 0, 2, 3, 1], [4, 5, 0, 2, 1, 3]],
   [[4, 0, 2, 1, 3], [3, 4, 5, 2, 0], [2, 0, 5, 4, 3, 1], [0, 4, 5, 2, 1]],
   [[2, 4, 3, 5, 1], [4, 3, 0, 1, 2], [5, 2, 1, 0, 4, 3], [0, 1, 5, 4, 3]],
   [[2, 4, 3, 5, 0], [2, 4, 3, 5, 1], [0, 4, 3, 2, 1], [5, 4, 2, 1, 0], [0, 2, 3, 4, 5, 1]],
   [[2, 1, 3, 4, 0], [5, 4, 3, 1, 0], [3, 4, 5, 2, 1], [5, 4, 1, 3, 2, 0], [1, 3, 5, 4, 2, 0]],
   [[4, 0, 2, 1, 3], [5, 0, 2, 1, 3], [4, 3, 2, 1, 5], [5, 4, 3, 1, 0], [0, 4, 1, 3, 2, 5]]]

/-- The table that `seed` forces. -/
def table (seed : List Word) : List Word :=
  let known := ([] :: (List.range 6).flatMap (fun y => (List.range y).map fun x => [x, y]) ++ seed).map
    fun w => ix.num w
  let s := known.foldl (fun s v => take ix #[] s v 0 0) (start ix)
  (complete ix 400 s known (Array.range ix.demands.size)).map (ix.words[·]!)

/-- Even places to the left, odd places to the right. -/
def tree {β : Type} [Inhabited β] : Nat → Array β → Tree β
  | 0, a => .leaf a[0]!
  | n + 1, a => if a.size ≤ 1 then .leaf a[0]! else
    .two (tree n ((Array.range ((a.size + 1) / 2)).map fun i => a[2 * i]!))
      (tree n ((Array.range (a.size / 2)).map fun i => a[2 * i + 1]!))

/-! ## Faces -/

/-- The words that serve each demand, with the number of the face and the place there. -/
abbrev Got := Array (List (Nat × Nat × Nat))

/-- The word that a face has for a demand, and its place there. -/
abbrev Has := Array (Option (Nat × Nat))

structure Data where
  ix : Index
  tables : Array (Array Word)
  /-- the words of each face, by table and order -/
  face : Face → Array Nat × Has

def Data.make : Data := Id.run do
  let six := Index.make 6
  let ix := Index.make 7
  let ts := (seeds.map fun s => (table six s).toArray).toArray
  let mut ids : Std.HashMap (Nat × Word) (Array Nat × Has) := {}
  for f in (List.range 6).map (base 6) ++ (List.range 6).flatMap (choices 6 6) do
    let vs := ts[f.table]!.map fun w => ix.num (ren f.order w)
    let mut h : Has := Array.replicate ix.demands.size none
    for h' : n in [0:vs.size] do
      let v := vs[n]
      h := ix.serves[v]!.foldl (fun h d => h.set! d (some (v, n))) h
    ids := ids.insert (f.table, f.order) (vs, h)
  return ⟨ix, ts, fun f => ids.getD (f.table, f.order) (#[], #[])⟩

variable (D : Data)

/-- What the faces have for each demand. -/
def Data.join (fs : List Face) : Got := Id.run do
  let mut got : Got := Array.replicate D.ix.demands.size []
  let mut k := 0
  for f in fs do
    let vs := (D.face f).1
    for h : n in [0:vs.size] do
      let v := vs[n]
      let ds := D.ix.serves[v]!
      if !(got[ds[0]!]!.any (·.1 == v)) then got := ds.foldl (fun got d => got.modify d ((v, k, n) :: ·)) got
    k := k + 1
  return got

/-- Two words of the faces `f` and `g`, with the numbers `k` and `k'`, that clash. -/
def Data.clash (f : Face) (k : Nat) (g : Face) (k' : Nat) : Option Hint := Id.run do
  let h := (D.face f).2
  let vs := (D.face g).1
  for h' : n in [0:vs.size] do
    let v := vs[n]
    let ds := D.ix.serves[v]!
    for h'' : m in [0:ds.size] do
      if let some (x, i) := h[ds[m]]! then
        if x != v then return some ⟨m, k, i, k', n⟩
  return none

/-- Does the last face go with the others? -/
def Data.last (fs : List Face) : Option Hint := Id.run do
  let k' := fs.length - 1
  let g := fs.getLastD ⟨0, []⟩
  let mut k := 0
  for f in fs.take k' do
    if let some h := D.clash f k g k' then return some h
    k := k + 1
  return none

/-- The lists that fit, and the clashes of the others. -/
def Data.sort (l : List (List Face)) : List (List Face) × List (Option Hint) :=
  let r := l.map fun fs => (fs, D.last fs)
  ((r.filter fun x => x.2.isNone).map (·.1), r.map (·.2))

/-! ## Words with all letters of the absent word -/

/-- What a refutation asks and what it uses. -/
structure Out where
  /-- a demand, and the word that does not count -/
  steps : Array (Nat × Option Nat)
  /-- the word on the left cannot be chosen, because the one on the right was, or a face has a word for the demand -/
  uses : Array (Nat × Option Nat × Nat)
  /-- words that lack a letter of the absent word, and that a face excludes -/
  outs : Array Nat

/-- Refute the state `s` in at most `most` steps. `many`: the demands that the absent word serves. -/
def refute (inside : Word) (w : Nat) (many all : Array Nat) (fixed : Got) (most : Nat) : Nat → St → Out → Option Out
  | 0, _, _ => none
  | fuel + 1, s, out =>
    if out.steps.size > most then none else
    let (d, k) := urgent s all
    if k == 100 then none else
    let (c, u) := ix.demands[d]!
    let but := if many.contains d then s.got[d]!.head?.map (·.1) else none
    let out := { out with steps := out.steps.push (d, but) }
    (u :: puts c u).reverse.foldl (init := some out) fun out v => do
      let out ← out
      let v := ix.num v
      if v == w || but == some v then return out
      if s.live[v]! then return ← refute inside w many all fixed most fuel (take ix many s v 0 0) out
      if inside.any (!has · ix.words[v]!) then return { out with outs := out.outs.push v }
      let ds := ix.serves[v]!
      match ds.find? fun d => !many.contains d && !fixed[d]!.isEmpty with
      | some d => return { out with uses := out.uses.push (v, none, d) }
      | none =>
        let d ← ds.find? fun d => !many.contains d && s.got[d]!.any (·.1 != v)
        let (x, _) ← s.got[d]!.find? (·.1 != v)
        return { out with uses := out.uses.push (v, some x, d) }

/-- The entries as a trie. -/
def trie : Nat → List (Word × Entry) → Trie
  | 0, _ => .no
  | fuel + 1, l => (List.range 7).foldr (init := .no) fun x next =>
    match l.filterMap (fun (v, e) => match v with | y :: ys => if x == y then some (ys, e) else none | [] => none) with
    | [] => next
    | sub => .alt x ((sub.find? (·.1.isEmpty)).map (·.2)) (trie fuel (sub.filter (!·.1.isEmpty))) next

/-- The certificate from the refutations of all cases. -/
def certify (inside : Word) (w : Nat) (many : Array Nat) (l : List (Got × Out)) : Book × List Case := Id.run do
  let mut bits : Array Bit := #[.here []]
  let mut bit : Std.HashMap Nat Nat := {}
  let mut outBit : Std.HashMap Nat Nat := {}
  let mut conf : Std.HashMap Nat (List Nat) := {}
  let mut claims : Array (List Claim) := #[]
  for (fixed, out) in l do
    let mut mine : List Claim := []
    let mut seen : Std.HashSet Nat := {}
    for (v, x, d) in out.uses do
      let b := bit.getD d bits.size
      if b == bits.size then
        bit := bit.insert d b
        bits := bits.push (.full ix.demands[d]!.1 ix.demands[d]!.2)
      for y in v :: x.toList do
        let l := conf.getD y []
        if !l.contains b then conf := conf.insert y (b :: l)
      if x.isNone && !seen.contains b then
        seen := seen.insert b
        let (_, k, n) := fixed[d]!.head!
        mine := ⟨b, 0, k, n⟩ :: mine
    for v in out.outs do
      let b := outBit.getD v bits.size
      if b == bits.size then
        outBit := outBit.insert v b
        bits := bits.push (.out ix.words[v]!)
      if !seen.contains b then
        seen := seen.insert b
        for m in (List.range 7) do
          let d := ix.serves[v]![m]!
          if !many.contains d then
            if let some (_, k, n) := fixed[d]!.find? (·.1 != v) then
              mine := ⟨b, m, k, n⟩ :: mine
              break
    claims := claims.push mine
  let mut entries : Std.HashMap Nat Entry := {}
  let mut found : Array (Word × Entry) := #[]
  let mut place : Std.HashMap (Nat × Option Nat) Nat := {}
  let mut clauses : Array Clause := #[]
  let mut starts : Array (Nat × List Nat) := #[]
  let mut start : Std.HashMap Nat Nat := {}
  let mut cases : List Case := []
  for ((_, out), mine) in l.zip claims.toList do
    let s := setBits (mine.map (·.bit))
    if let some i := start[s]? then
      cases := ⟨mine, i⟩ :: cases
      continue
    let mut steps : Array Nat := #[]
    for (d, but) in out.steps do
      match place[(d, but)]? with
      | some i => steps := steps.push i
      | none =>
        let (c, u) := ix.demands[d]!
        let mut kids := #[]
        for t in u :: puts c u do
          let v := ix.num t
          if v != w && but != some v && inside.all (has · t) then
            match entries[v]? with
            | some e => kids := kids.push (e.conf, e.own)
            | none =>
              let l := conf.getD v []
              let e : Entry := ⟨setBits l, 2 ^ bits.size, l, bits.size⟩
              bits := bits.push (.here t)
              entries := entries.insert v e
              found := found.push (t, e)
              kids := kids.push (e.conf, e.own)
        place := place.insert (d, but) clauses.size
        steps := steps.push clauses.size
        clauses := clauses.push ⟨c, u, but.map (ix.words[·]!),
            if but == some (ix.num u) then 0 else outBit.getD (ix.num u) 0, kids.toList⟩
    start := start.insert s starts.size
    cases := ⟨mine, starts.size⟩ :: cases
    starts := starts.push (s, steps.toList)
  let book := ⟨@tree _ ⟨.here []⟩ 20 bits, trie 8 found.toList, @tree _ ⟨⟨0, [], none, 0,
      []⟩⟩ 20 (if clauses.isEmpty then #[⟨0, [], none, 0, []⟩] else clauses),
    tree 20 (if starts.isEmpty then #[(0, [])] else starts)⟩
  return (book, cases.reverse)

/-- A refutation for each list of faces `l`. One letter is left out of all words: cases that differ only in words with
this letter share their refutation, so a letter is chosen by the steps for each case that shares. -/
def solve (D : Data) (inside : Word) (w : Nat) (many : Array Nat) (l : List (List Face)) : List (Got × Out) := Id.run do
  let ix := D.ix
  let zs := ((List.range 6).filter (!inside.contains ·)).toArray
  let words := (Array.range ix.words.size).filter fun v => v != w && inside.all (has · ix.words[v]!)
  let all := (Array.range ix.demands.size).filter fun d =>
    let (c, u) := ix.demands[d]!
    inside.all fun x => x == c || has x u
  let wordsOf := zs.map fun z => words.filter fun v => !has z ix.words[v]!
  let allOf := zs.map fun z => all.filter fun d => ix.demands[d]!.1 != z && !has z ix.demands[d]!.2
  let gots := l.map D.join
  -- the filled demands without the letter say which cases are the same
  let keys := gots.map fun got => allOf.map fun ds => ds.filter (fun d => !got[d]!.isEmpty) ++
    many.flatMap fun d => #[0] ++ (got[d]!.map (·.1)).toArray
  let mut count : Std.HashMap (Nat × Array Nat) Nat := {}
  for k in keys do
    for h : i in [0:k.size] do count := count.insert (i, k[i]) (count.getD (i, k[i]) 0 + 1)
  let mut known : Std.HashMap (Nat × Array Nat) (Nat × Option Out) := {}
  let mut result := []
  for (got, key) in gots.zip keys do
    let mut best : Option (Nat × Out) := none
    for most in [2, 10, 40, 160, 640, 2560] do
      for i in [0:zs.size] do
        let k := (i, key[i]!)
        let old := known[k]?
        if old.any fun (m, r) => r.isNone && m < most then known := known.erase k
        if !known.contains k then
          let mut need := got.map fun l => 1 - l.length
          for d in many do need := need.set! d (2 - got[d]!.length)
          let mut live := Array.replicate ix.words.size false
          let mut free := Array.replicate ix.demands.size 0
          for v in wordsOf[i]! do
            if ix.serves[v]!.all fun d => need[d]! > 0 || many.contains d then
              live := live.set! v true
              free := ix.serves[v]!.foldl (fun f d => f.modify d (· + 1)) free
          known := known.insert k (most, refute ix inside w many allOf[i]! got most 100 ⟨need, live, free, got⟩ ⟨#[], #[], #[]⟩)
        if let some (_, some r) := known[k]? then
          let c := r.steps.size * 1000 / count.getD k 1
          if best.all (c < ·.1) then best := some (c, r)
      if best.isSome then break
    if let some (_, r) := best then result := (got, r) :: result
  return result.reverse

/-- The lists that fit, and hints. -/
abbrev Sorted := List (List Face) × List (Option Hint)

/-- The plan: all lists of faces that fit. -/
def plan : Plan :=
  let n := 6
  let l := List.range n
  let near : List (List Sorted) := l.map fun a => l.map fun j => D.sort ((choices 6 n j).map fun f => [base n a, f])
  let p : Plan := ⟨near.map (·.map fun x => x.1.map fun fs => fs.getLastD ⟨0, []⟩), [], [], near.map (·.map (·.2)), [], [], []⟩
  let one := fun j => l.flatMap fun a => (p.near' a j).map fun f => [base n a, f]
  let two : List (List Sorted) := l.map fun j => l.map fun k => if j < k then D.sort (p.more (one j) k) else ([], [])
  let p : Plan := { p with two := two.map (·.map (·.1)), twoHints := two.map (·.map (·.2)) }
  let three : List (List (List Sorted)) := l.map fun j => l.map fun k => l.map fun m =>
    if j < k && k < m then D.sort (p.more (p.two' j k) m) else ([], [])
  let p : Plan := { p with three := three.map (·.map (·.map (·.1))), threeHints := three.map (·.map (·.map (·.2))) }
  { p with fourHints := l.map fun j => l.map fun k => l.map fun m => l.map fun h =>
      if j < k && k < m && m < h then (D.sort (p.more (p.three' j k m) h)).2 else [] }

/-- The certificate for the absent word `word` and the lists of faces `l`. -/
def cert (word : Word) (l : List (List Face)) : Book × List Case :=
  let w := D.ix.num word
  let many := D.ix.serves[w]!
  certify D.ix word w many (solve D word w many l)

open Lean Elab Term

deriving instance ToExpr for Tree
deriving instance ToExpr for Hint
deriving instance ToExpr for Face
deriving instance ToExpr for Entry
deriving instance ToExpr for Trie
deriving instance ToExpr for Bit
deriving instance ToExpr for Clause
deriving instance ToExpr for Book
deriving instance ToExpr for Claim
deriving instance ToExpr for Case
deriving instance ToExpr for Plan

/-- The six tables as trees. -/
elab "trees%" : term => return toExpr (((seeds.map (table (Index.make 6))).map fun t => tree 20 t.toArray))

/-- The plan. -/
elab "plan%" : term => return toExpr (plan Data.make)

/-- Certificates for absent words. Each is given by its letters after the first, `6`. -/
elab "certs%" w:str : term => do
  let D := Data.make
  let p := plan D
  let words := (w.getString.splitOn " ").map fun s => s.toList.map fun c => c.toNat - 48
  return toExpr <| words.map fun js => (js, cert D (6 :: js) (match (List.range 6).filter js.contains with
    | [j, k] => p.two' j k
    | [j, k, m] => p.three' j k m
    | _ => []))
end Cleap.Trace.Obs.FieldsEnv.Absent.Find
