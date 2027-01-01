#!/usr/bin/env python3
"""Step CA38P, by hand: disposable copies of the sources, with private names changed, code changed, or the three statements beside the landed functions.

  nix-shell toolchain.nix --run "python3 ca38p/copies.py DIR [COPY ...]"      (from agda/; DIR is a new directory for the copies)

Nothing in the repository is changed. The copy `landed` comes first, and the others start from it. So their seconds are those of the
files that changed and of what reads them. Each copy says what has to check and where it has to fail. The client files of CA37A, CA37B, CA37Q and CA38P are the
same, byte for byte, in the copies `beside`, `renamed-beside` and `changed-beside`.
"""
import hashlib, re, shutil, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
LANG, SELECT, WIDER, CHOOSE = "CA35B/Language.agda", "CA36A/Select.agda", "CA36A/Wider.agda", "CA37B/Choose.agda"
LIBRARY = ["CA36Q/Caller.agda", "CA36A/Wider.agda", "CA36B/GuardRight.agda", "CA35B/Run.agda"]
CLIENT = [f"CA37{p}/{m}.agda" for p in "ABQ" for m in ("Caller", "Controls")]
OURS = ["CA38P/Reply.agda", "CA38P/Replies.agda"]


class Copy:
    def __init__(self, root, name, base=None):
        self.root = root / name
        if base:                               # with Agda's files for what doesn't change
            shutil.copytree(root / base, self.root, copy_function=shutil.copy2)
            return
        self.root.mkdir(parents=True)          # never over an old one
        shutil.copytree(HERE / "src", self.root / "src")
        shutil.copytree(HERE / "clients", self.root / "clients", ignore=shutil.ignore_patterns("*.agdai"))
        (self.root / "x.agda-lib").write_text("name: x\ninclude: src clients\nflags: --safe -W error\n")

    def path(self, f): return self.root / "clients" / f
    def read(self, f): return self.path(f).read_text()
    def write(self, f, s): self.path(f).write_text(s)

    def put(self, f, old, new):
        s = self.read(f)
        assert s.count(old) == 1, (f, s.count(old), old)
        self.write(f, s.replace(old, new))

    def cut(self, f, start, end=None):
        s = self.read(f)
        assert s.count(start) == 1, (f, start)
        i = s.index(start)
        self.write(f, s[:i].rstrip() + "\n" + ("\n" + s[s.index(end, i):] if end else ""))

    def rename(self, f, names):
        s = self.read(f)
        for a, b in names.items():
            s, n = re.subn(r"(?<![^\s(){};])" + re.escape(a) + r"(?![^\s(){};])", b, s)
            assert n > 1, (f, a)
        self.write(f, s)

    def check(self, files):
        """Seconds, and the first error if there is one."""
        t = time.time()
        for f in files:
            o = subprocess.run(["agda", "+RTS", "-M3000M", "-RTS", f"clients/{f}"], cwd=self.root, capture_output=True, text=True)
            if o.returncode:
                lines = [l for l in o.stdout.splitlines() if not l.strip().startswith("Checking")]
                return time.time() - t, " ".join(lines[:3]).replace(str(self.root) + "/clients/", "")
        return time.time() - t, None

    def sums(self, files): return {f: hashlib.sha256(self.path(f).read_bytes()).hexdigest() for f in files}


def part(s, start, end):
    i = s.index(start)
    return s[i:s.index(end, i)].rstrip() + "\n"


def indent(s): return "".join("  " + l if l.strip() else l for l in s.splitlines(True))


def beside(c):
    """The three statements stand beside their functions, and the clients use them only."""
    st, ho = (HERE / "clients/CA38P/Statements.agda").read_text(), (HERE / "clients/CA38P/Holds.agda").read_text()
    line = "-" * 72 + "\n"
    words, first, second = part(st, "-- A guard's pair", line), part(st, "-- 2. After", line), part(st, "-- 3. Without", line)
    first_names = part(st, "-- 1. `names?`", line)
    p1, p2 = part(ho, "private\n  say-is", line), part(ho, "private\n  taken", line)
    p3 = part(ho, "private\n  module _ (H", "facts : Facts")
    every = """private
  every≡ : (n : Nat) {p q : Nat → Bool} → ((i : Nat) → i ≤ n → p i ≡ q i) → every n p ≡ every n q
  every≡ zero    h = h 0 tt
  every≡ (suc n) h = and≡ (h 0 tt) (every≡ n λ i i≤ → h (suc i) i≤)
    where
    and≡ : {a a′ c c′ : Bool} → a ≡ a′ → c ≡ c′ → (a && c) ≡ (a′ && c′)
    and≡ refl refl = refl

"""
    # `where` functions that a proof has to name become private functions of the module.
    s = c.read(LANG)
    i, j = s.index("  names? : Named H b"), s.index(line + "-- 6. Plans")
    old = s[i:j].split("    by : (a : Bool) → tested ≡ a → Named H b ⊎ No-names H b\n")
    assert len(old) == 2
    clauses = re.sub(r"^  (  by (true |false))", r"\1", old[1], flags=re.M).replace("  by true ", "  settling H b true ").replace("  by false ", "  settling H b false ")
    c.write(LANG, s[:i].rstrip() + "\n\nprivate\n  settling : (H : Condition) (b : Nat) (a : Bool) → tested H b ≡ a → Named H b ⊎ No-names H b\n" + clauses.rstrip()
            + "\n\nnames? : (H : Condition) (b : Nat) → Named H b ⊎ No-names H b\nnames? H b = settling H b (tested H b) refl\n\n" + s[j:])
    c.write(LANG, c.read(LANG) + "\n" + line + "-- CA38P's statement about `names?`\n\nmodule Listed where\n\n" + indent(words + "\n" + first_names + "\n" + every + p1))
    c.write(SELECT, c.read(SELECT) + "\n" + line + "-- CA38P's statement about `from-plan`\n\nmodule Exclusion where\n\n  open Listed\n\n" + indent(first + "\n" + p2))
    c.put(WIDER, """  try-pair H b u v u≤ v≤ = by (H u v) refl
    where
    named-or : H u v ≡ false → Named (or-pair u v H) b ⊎ No-names (or-pair u v H) b → Single H b ⊎ Fails H b u v
    named-or e (inl n) = inl (single-guard u v (u≤ , v≤) e n)
    named-or e (inr k) = inr λ _ → k
    by : (h : Bool) → H u v ≡ h → Single H b ⊎ Fails H b u v
    by true  e = inr λ d → absurd (trans (sym e) d)
    by false e = named-or e (names? (or-pair u v H) b)
""", """  by-named : (H : Condition) (b u v : Nat) → u ≤ b → v ≤ u → H u v ≡ false → Named (or-pair u v H) b ⊎ No-names (or-pair u v H) b → Single H b ⊎ Fails H b u v
  by-named H b u v u≤ v≤ e (inl n) = inl (single-guard u v (u≤ , v≤) e n)
  by-named H b u v u≤ v≤ e (inr k) = inr λ _ → k

  by-value : (H : Condition) (b u v : Nat) → u ≤ b → v ≤ u → (h : Bool) → H u v ≡ h → Single H b ⊎ Fails H b u v
  by-value H b u v u≤ v≤ true  e = inr λ d → absurd (trans (sym e) d)
  by-value H b u v u≤ v≤ false e = by-named H b u v u≤ v≤ e (names? (or-pair u v H) b)

  try-pair H b u v u≤ v≤ = by-value H b u v u≤ v≤ (H u v) refl
""")
    c.put(WIDER, "-- Names, one guard, or proof that neither is possible\n", """private
  outcome-of : (H : Condition) (b : Nat) → No-names H b → Single H b ⊎ None H b → Named H b ⊎ Single H b ⊎ (No-names H b × ((u v : Nat) → Guarded-by H b u v → ⊥))
  outcome-of H b un (inl g)    = inr (inl g)
  outcome-of H b un (inr none) = inr (inr (un , complete H b un none))

-- Names, one guard, or proof that neither is possible
""")
    c.put(WIDER, """  found : No-names H b → Single H b ⊎ None H b → Named H b ⊎ Single H b ⊎ (No-names H b × ((u v : Nat) → Guarded-by H b u v → ⊥))
  found un (inl g)    = inr (inl g)
  found un (inr none) = inr (inr (un , complete H b un none))
""", "")
    c.put(WIDER, "by (inr un) = found un (up-to", "by (inr un) = outcome-of H b un (up-to")
    c.write(WIDER, c.read(WIDER) + "\n" + line + "-- CA38P's statement about `decide`\n\nmodule First-pair where\n\n  open Listed\n\n" + indent(second + "\n" + p3))
    # CA38P: the same statements, now from there
    head = part(st, "{-# OPTIONS", "-- A guard's pair").replace("open import CA36A.Wider\n", "open import CA36A.Wider\nopen Listed public\nopen Exclusion public\nopen First-pair public\n")
    c.write("CA38P/Statements.agda", head + "\n" + st[st.index("record Facts"):])
    c.write("CA38P/Holds.agda", """{-# OPTIONS --safe --cubical-compatible #-}

module CA38P.Holds where

open import CA38P.Statements

facts : Facts
facts = record { names-found = names-hold ; guard-found = guard-holds ; pair-found = pair-holds }
""")
    # CA37A: its own test on two truth values, and no proof about private names
    c.write("CA37A/Hidden.agda", """{-# OPTIONS --safe --cubical-compatible #-}

module CA37A.Hidden where

open import Kics.Base
open import CA35B.Depths using (not)

same? : Bool → Bool → Bool
same? true  b = b
same? false b = not b
""")
    c.cut("CA37A/Table.agda", line + "-- 2. It's what `names?` says.")
    c.put("CA37A/Select.agda", "open import CA37A.Hidden using (try)\n", "")
    c.cut("CA37A/Select.agda", "  candidate-is :", line + "-- 3. The route")
    c.cut("CA37A/Select.agda", "private\n  tried :")
    for f, of in (("CA37A/Caller.agda", "quick-is"), ("CA37Q/Caller.agda", "wide-is")):
        c.write(f, c.read(f).replace(f"({of} r b)", f"({of} facts r b)"))
        assert f"{of} facts" in c.read(f)
    c.put("CA37A/Caller.agda", "open import CA37A.Select\n", "open import CA37A.Select\nopen import CA38P.Holds using (facts)\nopen import CA38P.Route using (quick-is)\n")
    c.put("CA37Q/Caller.agda", "open import CA37Q.Same using (as-route; wide-is)\n", "open import CA37Q.Same using (as-route)\nopen import CA38P.Holds using (facts)\nopen import CA38P.Route using (wide-is)\n")
    # CA37Q: only the route without its proofs
    c.path("CA37Q/Hidden.agda").unlink()
    c.put("CA37Q/Same.agda", "open import CA37Q.Hidden\n", "")
    c.cut("CA37Q/Same.agda", "private\n  module _ (H : Condition) (b : Nat) where")
    # CA37B: the three lemmas of CA38P.Reply
    c.write("CA37B/Hidden.agda", "{-# OPTIONS --safe --cubical-compatible #-}\n\nmodule CA37B.Hidden where\n\nopen import CA38P.Reply public\n")


def renamed(c):
    """Every private name that the clients reach gets another one."""
    c.rename(LANG, {"say": "answers-in-front", "same?": "agree?"})
    s = c.read(LANG)
    if "settling" in s: c.rename(LANG, {"settling": "from-test"})
    else:
        i = s.index("  names? = by tested refl")
        j = s.index("-" * 72, i)
        c.write(LANG, s[:i] + re.sub(r"\bby (?=tested|:|true|false)", "from-test ", s[i:j]) + s[j:])
    c.rename(SELECT, {"try": "each-exclusion"})
    c.rename(WIDER, {"up-to": "search-up", "try-pair": "this-pair"})
    if "by-value" in c.read(WIDER): c.rename(WIDER, {"by-value": "on-value", "by-named": "on-names", "outcome-of": "verdict"})
    c.rename("CA35B/Run.agda", {"tested-rows": "rows-behind-names", "branches-ended": "loops-ended", "if-apart-ended": "guard-ended"})
    c.rename(CHOOSE, {"unsaid": "without-names"})


def changed(c):
    """Other code with the same results: the test on truth values, the plan, the loop over exclusions and the one over numbers."""
    c.put(LANG, "  same? true  b = b\n  same? false b = not b\n", "  same? true  true  = true\n  same? true  false = false\n  same? false true  = false\n  same? false false = true\n")
    c.put(LANG, "  is-same true  b e = sym e\n  is-same false b e = sym (not-true b e)\n", "  is-same true  true  _ = refl\n  is-same false false _ = refl\n  is-same true  false ()\n  is-same false true  ()\n")
    s = c.read(LANG)
    i = s.index("plan : (r : Request) (b : Nat) → Plan r b")
    j = s.index("-" * 72, i) if "-" * 72 in s[i:] else len(s)
    c.write(LANG, s[:i] + """private
  behind : {r : Request} {b : Nat} → No-names (meant r) b → (u v : Nat) (rest : Request) → ((x y : Nat) → (meant rest x y && holds (not-both u v) x y) ≡ meant r x y)
         → Named (meant rest) b ⊎ No-names (meant rest) b → Plan r b
  behind un u v rest h (inr _) = no-way un
  behind un u v rest h (inl n) = by-guard u v rest n h un

  second : {r : Request} {b : Nat} (m : Maybe (Nat × Nat × Request)) → Splits r m → No-names (meant r) b → Plan r b
  second         (just (u , v , rest)) h un = behind un u v rest h (names? (meant rest) _)
  second         nothing               _ un = no-way un

  first : {r : Request} {b : Nat} → Named (meant r) b ⊎ No-names (meant r) b → Plan r b
  first {r} (inr un) = second (split r) (splits r) un
  first     (inl n)  = by-names n

plan : (r : Request) (b : Nat) → Plan r b
plan r b = first {r} {b} (names? (meant r) b)

""" + s[j:])
    c.put(SELECT, """  try (not-both u v ∷ l)   r b un h = by (names? (meant (without u v r)) b)
    where
    by : Named (meant (without u v r)) b ⊎ No-names (meant (without u v r)) b → Tried (not-both u v ∷ l) r b
    by (inl n) =""", """  try (not-both u v ∷ l)   r b un h = by (λ _ → try l r b un λ a i → h a (inr i)) (names? (meant (without u v r)) b)
    where
    by : (⊤ → Tried l r b) → Named (meant (without u v r)) b ⊎ No-names (meant (without u v r)) b → Tried (not-both u v ∷ l) r b
    by rest (inl n) =""")
    c.put(SELECT, "    by (inr k) = later (try l r b un λ a i → h a (inr i))\n", "    by rest (inr k) = later (rest tt)\n")
    c.put(WIDER, """by (h 0 tt) (up-to m λ i i≤ → h (suc i) i≤)
    where
    by : A ⊎ P 0 → A ⊎ ((i : Nat) → i ≤ m → P (suc i)) → A ⊎ ((i : Nat) → i ≤ suc m → P i)
    by (inl a) _       = inl a
    by (inr p) (inl a) = inl a
    by (inr p) (inr q) = inr""", """by (h 0 tt)
    where
    and-then : P 0 → A ⊎ ((i : Nat) → i ≤ m → P (suc i)) → A ⊎ ((i : Nat) → i ≤ suc m → P i)
    by : A ⊎ P 0 → A ⊎ ((i : Nat) → i ≤ suc m → P i)
    by (inl a) = inl a
    by (inr p) = and-then p (up-to m λ i i≤ → h (suc i) i≤)
    and-then p (inl a) = inl a
    and-then p (inr q) = inr""")
    if "module Listed" in s:       # the proof beside the changed test
        c.put(LANG, "    same-is true  c = refl\n    same-is false c = refl\n", "    same-is true  true  = refl\n    same-is true  false = refl\n    same-is false true  = refl\n    same-is false false = refl\n")
    if "module First-pair" in c.read(WIDER):   # and beside the changed loop
        c.put(WIDER, " with h 0 tt | e 0 tt | up-to m (λ i i≤ → h (suc i) i≤) | first-is m (λ i i≤ → h (suc i) i≤) (λ i → k (suc i)) (λ i i≤ → e (suc i) i≤)\n      ... | inl _ | d | _     | _ =",
              " with h 0 tt | e 0 tt\n      ... | inl _ | d =")
        c.put(WIDER, "      ... | inr _ | d | inl _ | l =", "      ... | inr _ | d with up-to m (λ i i≤ → h (suc i) i≤) | first-is m (λ i i≤ → h (suc i) i≤) (λ i → k (suc i)) (λ i i≤ → e (suc i) i≤)\n      ...   | inl _ | l =")
        c.put(WIDER, "      ... | inr _ | d | inr _ | l =", "      ...   | inr _ | l =")


def touched(c):
    """The same sources with one more comment, to see what checking them again costs."""
    c.write(LANG, c.read(LANG) + "\n-- The end\n")


def last_pair(c):
    """Other results with the same type: where two pairs work, the later one is taken."""
    c.put(WIDER, """    by (inl a) _       = inl a
    by (inr p) (inl a) = inl a
""", """    by _       (inl a) = inl a
    by (inl a) (inr _) = inl a
""")


def without_statement(c): c.cut(WIDER, "-" * 72 + "\n-- CA38P's statement about `decide`")


# name: (changes, where it has to fail: None, or the file's start)
COPIES = {
    "landed": ([], None),
    "touched": ([touched], None),
    "renamed": ([renamed], "CA37"),
    "changed": ([changed], "CA37"),
    "beside": ([beside], None),
    "renamed-beside": ([beside, renamed], None),
    "changed-beside": ([beside, changed], None),
    "last-pair-beside": ([beside, last_pair], "CA36A/Wider"),
    "last-pair-untold": ([beside, last_pair, without_statement], "CA38P/Statements"),
}


def main():
    root, chosen = Path(sys.argv[1]).resolve(), sys.argv[2:] or list(COPIES)
    kept, ok = None, True
    clients = [str(p.relative_to(HERE / "clients")) for d in ("CA37A", "CA37B", "CA37Q", "CA38P") for p in sorted((HERE / "clients" / d).glob("*.agda")) if p.name not in ("Program.agda", "Blocked.agda")]
    for name in chosen:
        changes, where = COPIES[name]
        c = Copy(root, name, None if name == "landed" else "landed")
        for f in changes: f(c)
        lib, e = c.check(LIBRARY)
        cli = ours = 0.0
        fails = []
        if e: fails = [e]
        elif where:                     # each client for itself
            for f in CLIENT[::2] + OURS:
                e = c.check([f])[1]
                if e: fails.append(f"{f}: {e}")
        else:
            cli, e = c.check(CLIENT)
            if e is None: ours, e = c.check(OURS)
            if e: fails = [e]
        good = (not fails) if where is None else bool(fails) and any(where in f for f in fails)
        if "beside" in name and where is None:
            sums = c.sums([f for f in clients if c.path(f).exists() and f != CHOOSE])
            good = good and (kept is None or kept == sums)
            kept = sums
        ok &= good
        print(f"{name}: library {lib:.0f} s, clients {cli:.0f} s, CA38P {ours:.0f} s; " + ("as said" if good else "NOT AS SAID"))
        for f in fails: print("  " + f[:330])
        sys.stdout.flush()
    sys.exit(not ok)


if __name__ == "__main__":
    main()
