import Lean

/-!
# What passes between the two processes (step M72), private to this directory

A reply is a file with one line, a payload of a stated length, and a last line. The first line has the number that the parent chose for this one request, so that
the reply to another request isn't taken for this one. The payload is a term of constructors and numbers as text. **Reading it is total**: any text gives a term or
an error, within a limit on its nodes. A term that is read has only constants of `allowed` or constructors and inductive types of the environment. Whether it
is the reply to the request is for the kernel to say.
-/

open Lean

namespace M72

/-- What went wrong. Each of them leads to today's command. -/
inductive Failure where
  /-- Before a process is started: a number or the term is over the limit. -/
  | tooLarge (what : String) (size limit : Nat)
  | timeout (milliseconds : Nat)
  /-- The process ended by itself without a reply. A code over 128 is a signal. -/
  | exit (code : UInt32)
  /-- The worker says that it can't: no code for a definition, or an error while it ran. -/
  | unable (why : String)
  | tooLong (bytes : Nat)
  | malformed (why : String)
  | stale
  | truncated
  /-- The reply is whole, but this process can't read it or make its message within its own limits. -/
  | unread (why : String)
  deriving Repr, DecidableEq

def Failure.text : Failure → String
  | .tooLarge what size limit => s!"{what} is {size}, over the limit of {limit}"
  | .timeout ms => s!"no reply within {ms} ms"
  | .exit code => s!"the process ended with code {code} and no reply"
  | .unable why => s!"the search didn't run: {why}"
  | .tooLong bytes => s!"the reply is too long: {bytes} bytes"
  | .malformed why => s!"the reply is malformed: {why}"
  | .stale => "the reply is to another request"
  | .truncated => "the reply is truncated"
  | .unread why => s!"the reply can't be read here: {why}"

/-! ## Terms as text -/

/-- Constants that a literal has besides constructors and types: numbers as Lean's elaborator writes them. -/
def allowed : List Name := [``OfNat.ofNat, ``instOfNatNat, ``instOfNat, ``Neg.neg, ``Int.instNegInt, ``Int.neg]

/-- Prefix form, one word for each node: `a` an application, `c` a constant with its number of levels, `n` a number,
`s` a text as the numbers of its characters. All levels are zero. -/
def write (e : Expr) : Except String (Array String) := go e #[]
where
  go : Expr → Array String → Except String (Array String)
    | .app f x, out => do go x (← go f (out.push "a"))
    | .const n ls, out =>
      if ls.all (·.isEquiv .zero) then .ok (out.push s!"c{ls.length}:{n}") else .error s!"a level of {n}"
    | .lit (.natVal n), out => .ok (out.push s!"n{n}")
    | .lit (.strVal t), out => .ok (out.push ("s" ++ ",".intercalate (t.toList.map (toString ·.toNat))))
    | .mdata _ e, out => go e out
    | e, _ => .error s!"{e.ctorName} in a literal"

def known (env : Environment) (n : Name) : Bool :=
  allowed.contains n || match env.find? n with
    | some (.ctorInfo _) | some (.inductInfo _) => true
    | _ => false

def leaf (env : Environment) (w : String) : Except String Expr :=
  if w.startsWith "n" then match (w.drop 1).toString.toNat? with
    | some n => .ok (mkRawNatLit n)
    | none => .error "a number"
  else if w.startsWith "s" then match (((w.drop 1).toString.splitOn ",").filter (· ≠ "")).mapM String.toNat? with
    | some cs => if cs.all Nat.isValidChar then .ok (mkStrLit (String.ofList (cs.map Char.ofNat))) else .error "a character"
    | none => .error "a text"
  else if w.startsWith "c" then match (w.drop 1).toString.splitOn ":" with
    | [k, name] => match k.toNat? with
      | some k =>
        let n := name.toName
        if k > 4 then .error "too many levels" else if known env n then .ok (.const n (List.replicate k .zero)) else .error s!"the constant {name} isn't allowed"
      | none => .error "the number of levels"
    | _ => .error "a constant"
  else .error "an unknown word"

/-- Words from the last to the first, with the terms read so far on a stack. -/
def readWords (env : Environment) (ws : List String) : Except String Expr := do
  let stack ← ws.foldrM (init := ([] : List Expr)) fun w stack =>
    if w == "a" then match stack with
      | f :: x :: rest => .ok (.app f x :: rest)
      | _ => .error "an application without its parts"
    else return (← leaf env w) :: stack
  match stack with
  | [e] => .ok e
  | _ => .error s!"{stack.length} terms"

/-! ## The frame -/

/-- The worker's own clock, in microseconds: code, run, text. -/
structure Inside where
  code : Nat := 0
  run : Nat := 0
  text : Nat := 0

def frame (nonce : Nat) (t : Inside) (payload : String) : String :=
  s!"M72 {nonce} {payload.utf8ByteSize} {payload.hash} {t.code} {t.run} {t.text}\n{payload}\nEND {nonce}\n"

def frameFailure (nonce : Nat) (why : String) : String := s!"M72 {nonce} UNABLE\n{why}\nEND {nonce}\n"

/-- The payload of a reply to this request, or what is wrong with the file. -/
def unframe (nonce : Nat) (s : String) : Except Failure (String × Inside) := do
  let first :: rest := s.splitOn "\n" | throw (.malformed "empty")
  let mark :: n :: more := first.splitOn " " | throw (.malformed "the first line")
  unless mark == "M72" do throw (.malformed "the first line")
  let some n := n.toNat? | throw (.malformed "the request's number")
  unless n == nonce do throw .stale
  match more with
  | ["UNABLE"] => throw (.unable ("\n".intercalate (rest.take 3 |>.filter (!·.startsWith "END"))))
  | [size, hash, code, run, text] =>
    let [some size, some hash, some code, some run, some text] := [size, hash, code, run, text].map String.toNat? | throw (.malformed "the first line")
    let [payload, last, ""] := rest | throw .truncated
    unless last == s!"END {nonce}" && payload.utf8ByteSize == size do throw .truncated
    unless payload.hash.toNat == hash do throw (.malformed "the check sum")
    return (payload, ⟨code, run, text⟩)
  | _ => throw .truncated

/-- **From the file's text to a term.** -/
def receive (env : Environment) (nonce nodes : Nat) (s : String) : Except Failure (Expr × Inside) := do
  let (payload, t) ← unframe nonce s
  let ws := payload.splitOn " "
  if ws.length > nodes then throw (.malformed s!"{ws.length} nodes")
  match readWords env ws with
  | .ok e => return (e, t)
  | .error why => throw (.malformed why)

end M72
