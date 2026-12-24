import NatRecursion.Judge

/-!
# The controls of the judge

`controls BASELINE RECORDS` judges `NatFixtures`, first as it is and then with one input altered at a time. Each altered input
must be refused, and for the reason given here: a refusal for another reason is a failure of the control. The exit
code is 0 if all came out as expected.

`LEAN_RELEASE` is as for `check`; the fixtures are found by `LEAN_PATH`.
-/

open Lean NatRecursion

structure Control where
  name : String
  input : Input
  /-- Whether the whole must pass. -/
  accepted : Bool := false
  /-- What the report must say; the text describes it. -/
  expected : String
  holds : Report → Bool

/-- Another body for `n`, of the same type. -/
def withBody (src : Source) (n : Name) (e : Expr) : Source := fun m =>
  if m != n then src m else match src m with
    | some (.defnInfo d) => some (.defnInfo { d with value := e })
    | some (.thmInfo t) => some (.thmInfo { t with value := e })
    | c => c

def withConstant (src : Source) (c : ConstantInfo) : Source := fun m => if m == c.name then some c else src m

def outcomeOf (r : Report) (n : Name) : Option Outcome := (r.judged.find? (·.name == n)).map (·.outcome)

/-- `plain` is the report on the change with nothing altered. On 4.38.0-rc2 it marks most statements already, since
`PProd` is in another universe there. -/
def controls (src : Source) (base : Input) (plain : Report) : Except String (List Control) := do
  let get (n : Name) : Except String ConstantInfo := match src n with
    | some c => .ok c
    | none => .error s!"{n} isn't there"
  let clients (n : String) : Name := .str `NatFixtures n
  let changed := withChange src
  let u := Level.param (← get replaced).levelParams.head!
  -- The same type and equation, and another way to it: one more step of `ind` around the approved body.
  let .lam a motive (.lam b nat (.lam c step _ d) d') d'' := approved u | throw "the approved body has another form"
  let less := mkApp4 (.const ``LT.lt [.zero]) (.const ``Nat []) (.const ``instLTNat []) (.bvar 0) (.bvar 2)
  let once := mkApp2 (.bvar 0) (.bvar 1) <| .lam `m (.const ``Nat [])
    (.lam `h less (mkAppN (approved u) #[.bvar 4, .bvar 1, .bvar 2]) .default) .default
  let detour : Expr := .lam a motive (.lam b nat (.lam c step once d) d') d''
  let real := `NatRecursion.strongRecOn
  let pair : ConstantInfo := match ← get replaced with
    | .defnInfo d => .defnInfo { d with name := real, value := detour }
    | c => c
  -- `if n.beq n then n else n`, which stops the kernel from unfolding at an open number, and plain `n` instead
  let helper := ``WellFounded.Nat.eager
  let half ← get (clients "half_le")
  let both ← get (clients "both")
  let big ← get (.str (clients "Size") "big")
  let swap ← get (clients "and_swap")
  -- As if these were the files: compiled over a core with the change, over the release, or over it to be changed here.
  let on (s : Source) : Input := { base with arm := .rebuilt, tree := s }
  let onStock (s : Source) : Input := { base with arm := .stock, tree := s }
  let onFrozen (s : Source) : Input := { base with arm := .frozen, tree := s }
  let coreFaultAt (n : Name) (r : Report) := r.core.any (·.1 == n)
  let choice := encode ``Classical.choice
  let row (n : Name) (f : Row → Row) : Input :=
    { on changed with baseline := base.baseline.modify (encode n) f }
  let record (n : Name) (f : Record → Record) : Input := { on changed with records := base.records.modify n f }
  let token := clients "Token"
  let one := token.str "one"
  let two := token.str "two"
  let marked (r : Report) (n : Name) (thm : Name) :=
    r.definitions.any (fun d => d.name == n && !d.verdict.keeps) && r.judged.any fun j => j.name == thm && j.meansOther
  let is (r : Report) (n : Name) (v : Verdict) := r.definitions.any fun d => d.name == n && d.verdict == v
  -- Whether a statement rests on a changed definition, and on one that says something else.
  let marks (r : Report) (n : Name) := (r.judged.find? (·.name == n)).map fun j => (j.readOver, j.meansOther)
  -- The law's own statement, by choice from its proof.
  let byChoice : Source := fun n => match base.lawSource n with
    | some (.thmInfo t) =>
      let value := mkApp2 (.const ``Classical.choice [.zero]) t.type (mkApp2 (.const ``Nonempty.intro [.zero]) t.type t.value)
      some (.thmInfo (if n == `NatRecursion.utf8Encode then { t with value } else t))
    | c => c
  let own : Expr := match half.type, bodyOf? half with
    | .forallE n t b _, some v => .lam n t (mkApp2 (.const ``Classical.choice [.zero]) b
        (mkApp2 (.const ``Nonempty.intro [.zero]) b (.app v (.bvar 0)))) .default
    | t, _ => t
  -- `(countdown 2).1.length = 2` by computation alone
  let len : Expr := mkApp2 (.const ``List.length [.zero]) (.const ``Nat []) (mkApp3 (.const ``Subtype.val [1])
    (.app (.const ``List [.zero]) (.const ``Nat [])) (.lam `l (.app (.const ``List [.zero]) (.const ``Nat []))
      (mkApp3 (.const ``Eq [1]) (.const ``Nat []) (mkApp2 (.const ``List.length [.zero]) (.const ``Nat []) (.bvar 0))
        (mkRawNatLit 2)) .default) (.app (.const (clients "countdown") []) (mkRawNatLit 2)))
  let computes : ConstantInfo := .thmInfo
    { name := clients "computes", levelParams := [], all := []
      type := mkApp3 (.const ``Eq [1]) (.const ``Nat []) len (mkRawNatLit 2)
      value := mkApp2 (.const ``Eq.refl [1]) (.const ``Nat []) (mkRawNatLit 2) }
  let computing (i : Input) : Input :=
    { i with tree := withConstant i.tree computes, roots := base.roots.push (computes.name, `NatFixtures.Clients) }
  -- A definition that computes with choice, of which nothing was said.
  let hidden : ConstantInfo := .defnInfo
    { name := clients "unrecorded", levelParams := [], type := .const ``Nat []
      value := mkApp2 (.const ``Classical.choice [1]) (.const ``Nat [])
        (mkApp2 (.const ``Nonempty.intro [1]) (.const ``Nat []) (.const ``Nat.zero []))
      hints := .abbrev, safety := .safe }
  return [
    { name := "the release as it is", input := onStock src, expected := "half_le is over its budget"
      holds := fun r => outcomeOf r half.name == some .gains && r.core.isEmpty },
    { name := "the change", input := on changed, accepted := true, expected := "accepted", holds := (·.passes) },
    { name := "the change, put into the release's files here", input := onFrozen src, accepted := true
      expected := "accepted", holds := (·.passes) },
    { name := "the change, unaffected clients", input := on changed, accepted := true
      expected := "and_swap needs no axiom, both keeps its own use of choice, within its budget"
      holds := fun r => r.judged.any (fun j => j.name == swap.name && j.row.axioms.isEmpty && j.outcome == .kept)
        && r.judged.any (fun j => j.name == both.name && j.row.axioms.contains choice && j.outcome == .kept) },
    { name := "the change, in the meaning of a statement", input := on changed, accepted := true
      expected := "countdown_length is marked as resting on the operator, and no other"
      holds := fun r => r.judged.all fun j => j.restsOnReplaced == (j.name == clients "countdown_length") },
    -- The definition under review.
    { name := "another body, of the same type and with the same equation", input := on (withBody src replaced detour)
      expected := "core: Nat.strongRecOn has another body", holds := coreFaultAt replaced },
    { name := "the same, and the pair that it is compared with altered alike"
      input := on (withConstant (withBody src replaced detour) pair)
      expected := "core: Nat.strongRecOn has another body", holds := coreFaultAt replaced },
    { name := "another body in files that the approved one is put into", input := onFrozen (withBody src replaced detour)
      expected := "core: Nat.strongRecOn isn't the release's in the files", holds := coreFaultAt replaced },
    { name := "the change, in files said to be the release's", input := onFrozen changed
      expected := "core: Nat.strongRecOn isn't the release's in the files", holds := coreFaultAt replaced },
    { name := "the release's files, said to be compiled over the change", input := on src
      expected := "core: Nat.strongRecOn isn't the approved one in the files, and half_le is over its budget"
      holds := fun r => coreFaultAt replaced r && outcomeOf r half.name == some .gains },
    { name := "a helper of the change altered, the change itself as approved"
      input := on (withBody changed helper (.lam `n (.const ``Nat []) (.bvar 0) .default))
      expected := "core: WellFounded.Nat.eager has another body", holds := coreFaultAt helper },
    { name := "another constant of core with an axiom of its own in place of its proof"
      input := on (fun n => if n == ``Nat.lt_irrefl then (changed n).map fun c =>
        .axiomInfo { c.toConstantVal with isUnsafe := false } else changed n)
      expected := "core: Nat.lt_irrefl differs", holds := coreFaultAt ``Nat.lt_irrefl },
    { name := "the body under review hidden", expected := "core: Nat.strongRecOn differs"
      input := on (fun n => if n == replaced then (src n).map fun c =>
        .axiomInfo { c.toConstantVal with isUnsafe := false } else src n)
      holds := coreFaultAt replaced },
    -- R1: a root that nobody asked for, and one that is gone.
    { name := "an unrecorded computation with choice", expected := "unrecorded is over the policy"
      input := { on (withConstant changed hidden) with roots := base.roots.push (hidden.name, `NatFixtures.Clients) }
      holds := fun r => outcomeOf r hidden.name == some .newGains },
    { name := "a theorem gone from the tree", expected := "half_le is missing"
      input := { on changed with roots := base.roots.filter (·.1 != half.name) }
      holds := fun r => r.missing.any (fun m => m.1 == encode half.name && !m.2) },
    { name := "a module that the baseline doesn't have", expected := "NatFixtures.New isn't in the baseline"
      input := { on changed with roots := base.roots.map fun (n, m) =>
        (n, if n == swap.name then `NatFixtures.New else m) }
      holds := fun r => r.newModules == #[`NatFixtures.New] },
    { name := "nothing to check", expected := "refused, all missing"
      input := { on changed with roots := #[] }, holds := fun r => !r.passes && !r.missing.isEmpty },
    -- The statement, and what it needed.
    { name := "a theorem with a weaker statement", expected := "half_le has another statement"
      input := on (withConstant changed (.thmInfo
        { name := half.name, levelParams := [], type := .const ``True [], value := .const ``True.intro [], all := [] }))
      holds := fun r => outcomeOf r half.name == some .changed },
    { name := "the baseline's statement altered", expected := "half_le has another statement"
      input := record half.name fun r => { r with terms := [.sort .zero] }
      holds := fun r => outcomeOf r half.name == some .changed },
    { name := "a written theorem with a name like the compiler's, its statement altered"
      expected := "_own has another statement"
      input := record (clients "_own") fun r => { r with terms := [.sort .zero] }
      holds := fun r => outcomeOf r (clients "_own") == some .changed },
    { name := "the same theorem gone from the tree", expected := "_own is missing"
      input := { on changed with roots := base.roots.filter (·.1 != clients "_own") }
      holds := fun r => r.missing.contains (encode (clients "_own"), false) },
    { name := "the compiler's own matcher with another statement", accepted := true
      expected := "accepted, as a matter of numbering"
      input := record (.str (clients "step") "match_1") fun r => { r with terms := r.terms.set 0 (.sort .zero) }
      holds := fun r => outcomeOf r (.str (clients "step") "match_1") == some .changed },
    { name := "a smaller budget in the baseline", expected := "half_le is over its budget"
      input := row half.name fun r => { r with axioms := [] }
      holds := fun r => outcomeOf r half.name == some .gains },
    { name := "a definition under a statement altered", accepted := true
      expected := "step_zero is marked as resting on a changed definition, and exists_length isn't"
      input := record (clients "step") fun r => { r with terms := r.terms.set 1 (.sort .zero) }
      holds := fun r => marked r (clients "step") (clients "step_zero")
        && marks r (clients "exists_length") == marks plain (clients "exists_length") },
    { name := "a definition with another text that is the same function", accepted := true
      expected := "step is convertible to the baseline's, and step_zero says what it said"
      input := record (clients "step") fun r =>
        { r with terms := r.terms.modify 1 (Expr.app (.lam `f r.terms.head! (.bvar 0) .default)) }
      holds := fun r => is r (clients "step") .convertible
        && marks r (clients "step_zero") == ((marks plain (clients "step_zero")).map fun (_, other) => (true, other)) },
    { name := "a definition of core proved equal to the baseline's", accepted := true
      expected := "List.utf8Encode is equal by its law, and push_eq says what it said"
      input := on changed
      holds := fun r => is r ``List.utf8Encode (.equal `NatRecursion.utf8Encode)
        && (marks r (clients "push_eq")).any (·.1)
        -- What is left: the operator itself has another body too, and on 4.38.0-rc2 there is `PProd`.
        && (r.definitions.filter (!·.verdict.keeps)).all (fun d => [replaced, ``PProd].contains d.name)
        && (r.definitions.any (·.name == ``PProd) ||
          (r.judged.filter (·.meansOther)).map (·.name) == #[clients "countdown_length"]) },
    { name := "the same without the law", accepted := true, expected := "push_eq is marked"
      input := { on changed with laws := {} }, holds := (marked · ``List.utf8Encode (clients "push_eq")) },
    { name := "a law about something else", accepted := true, expected := "push_eq is marked"
      input := { on changed with laws := ({} : NameMap Name).insert ``List.utf8Encode half.name }
      holds := (marked · ``List.utf8Encode (clients "push_eq")) },
    { name := "a law that needs choice", accepted := true, expected := "push_eq is marked"
      input := { on changed with lawSource := byChoice }
      holds := (marked · ``List.utf8Encode (clients "push_eq")) },
    -- Types. Each is one unit, and the statement's own text says nothing of the change.
    { name := "a type that had one constructor and has two", accepted := true, expected := "idToken is marked"
      input := { on changed with
        baseline := base.baseline.erase (encode two), baselineRows := base.baselineRows.filter (·.name != encode two)
        records := (base.records.modify token fun r => { r with names := r.names.erase two }).erase two }
      holds := (marked · token (clients "idToken")) },
    { name := "a type whose constructors were in another order", accepted := true, expected := "idToken is marked"
      input := record token fun r => { r with names := [token, two, one] }
      holds := (marked · token (clients "idToken")) },
    { name := "a type in a group with another one", accepted := true, expected := "idToken is marked"
      input := record token fun r => { r with numbers := r.numbers.set 2 2, names := token :: r.names }
      holds := (marked · token (clients "idToken")) },
    { name := "a type with another index", accepted := true, expected := "idToken is marked"
      input := record token fun r => { r with numbers := r.numbers.set 1 1 }
      holds := (marked · token (clients "idToken")) },
    { name := "a constructor with another type", expected := "it has another statement, and idToken is marked"
      input := record one fun r => { r with terms := [.sort .zero] }
      holds := fun r => outcomeOf r one == some .changed && marked r one (clients "idToken") },
    { name := "a rule of the recursor that was another", accepted := true, expected := "idToken is marked"
      input := record (token.str "rec") fun r => { r with terms := r.terms.set 1 (.sort .zero) }
      holds := (marked · (token.str "rec") (clients "idToken")) },
    { name := "a type that was in another universe"
      expected := "it matters at proofs and not at data, though both statements reach the type"
      input := record (clients "Both") fun r =>
        let without : Level := .max (.param (.num `u 0)) (.param (.num `u 1))
        { r with terms := r.terms.map (·.replaceLevel fun | .max _ _ => some without | _ => none) }
      holds := fun r => is r (clients "Both") .moved && r.definitions.any (fun d => d.name == clients "Both" && d.claims == 2)
        && (marks r (clients "twice_proof")).any (·.2)
        -- `First` reaches it only by a constructor of the type that it is defined together with.
        && (marks r (clients "first_refl")).any (·.2)
        && marks r (clients "twice_data") == (marks plain (clients "twice_data")).map fun (_, other) => (true, other) },
    { name := "two statements with one fingerprint", expected := "half_le has another statement"
      input := record half.name fun r => { r with terms := [.const ``True []] }
      holds := fun r => outcomeOf r half.name == some .changed },
    { name := "a statement that the baseline has no record of", expected := "half_le has another statement"
      input := { on changed with records := base.records.erase half.name }
      holds := fun r => outcomeOf r half.name == some .changed },
    -- Choice beside the change.
    { name := "choice of its own beside the change", expected := "half_le is over its budget"
      input := on (withBody changed half.name own)
      holds := fun r => outcomeOf r half.name == some .gains },
    { name := "the proof of a theorem hidden", expected := "half_le needs an axiom, itself"
      input := on (withConstant changed (.axiomInfo { half.toConstantVal with isUnsafe := false }))
      holds := fun r => outcomeOf r half.name == some .gains },
    { name := "a dependency that isn't there", expected := "exists_length rests on something that isn't declared"
      input := on (fun n => if n == clients "step" then none else changed n)
      holds := fun r => outcomeOf r (clients "exists_length") == some .blocked && !r.passes },
    -- The kernel.
    { name := "a client that computes, over the release", input := computing (onStock src)
      expected := "computes is refused by the kernel"
      holds := fun r => outcomeOf r computes.name == some .refused },
    { name := "a client that computes, over the change", input := computing (on changed), accepted := true
      expected := "computes is new, within the policy"
      holds := fun r => outcomeOf r computes.name == some .newName },
    { name := "a constructor with another type than the kernel gives it"
      input := on (withConstant changed (match big with
        | .ctorInfo c => .ctorInfo { c with type := .const (clients "Size") [] } | c => c))
      expected := "the recursor isn't what the kernel makes"
      holds := fun r => r.core.any fun f => f.2 == "isn't what the kernel makes" },
    { name := "a proof of something else", expected := "and_swap is refused by the kernel"
      input := on (withBody changed swap.name (.const ``True.intro []))
      holds := fun r => outcomeOf r swap.name == some .refused }]

def main (args : List String) : IO UInt32 := do
  let [baseline, records] := args | IO.eprintln "usage: controls BASELINE RECORDS"; return 2
  let some dir ← IO.getEnv "LEAN_RELEASE" | IO.eprintln "controls: LEAN_RELEASE isn't set"; return 2
  searchPathRef.set [dir]
  let r ← importModules #[{ module := `Init }, { module := `Std }, { module := `Lean }] {} (loadExts := false)
  initSearchPath (← findSysroot)
  let t ← load #[`NatFixtures.Clients]
  let l ← importModules #[{ module := `NatRecursion.Laws }] {} (loadExts := false)
  let mut table : Std.HashMap String Row := {}
  let mut rows := #[]
  for l in ← IO.FS.lines baseline do
    match Row.parse l with
    | .ok row => table := table.insert row.name row; rows := rows.push row
    | .error e => IO.eprintln e; return 1
  let base : Input := { arm := .stock, tree := t.env.find?, release := r.find?, isCore := fun n => isCore (moduleOf t.env n)
                        written := isWritten t.env
                        roots := t.roots, further := furtherOfCore r, baseline := table, baselineRows := rows
                        records := ← readRecords records, laws := lawsOf, lawSource := l.find? }
  let plain ← judge { base with arm := .rebuilt, tree := withChange t.env.find? }
  match controls t.env.find? base plain with
  | .error e => IO.eprintln e; return 1
  | .ok cs =>
    let mut bad := 0
    for c in cs do
      let r ← judge c.input
      let ok := c.holds r && r.passes == c.accepted
      unless ok do bad := bad + 1
      IO.println s!"{if ok then "ok   " else "WRONG"} {c.name}: {c.expected}"
      unless ok do
        IO.println s!"      core {r.core}, refused {r.state.refused}, missing {r.missing}, \
          {(r.judged.filter (!·.passes)).map fun j => (j.name, j.outcome.text)}"
    IO.println s!"{cs.length} controls, {bad} wrong"
    return if bad == 0 then 0 else 1
