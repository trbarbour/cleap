"""Lean modules from the lessons of search.rs (step REP194). Nothing trusts this program: the kernel checks what it writes.

    python3 scripts/rep194/write.py lessons.txt

It writes Cleap/Tests/REP194Lessons.lean, REP194Part0.lean to REP194Part7.lean, and REP194Search.lean.
"""
import pathlib
import sys

DIGITS = 47  # of 11 bits, in one number
CHARS = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
COST = 20000  # of one theorem, about 10 seconds
PARTS = 8
HERE = pathlib.Path(__file__).resolve().parents[2] / "Cleap/Tests"


def text(digits):
    """The digits as text, in lines."""
    out = []
    for i in range(0, len(digits), DIGITS):
        n = 1
        for d in reversed(digits[i:i + DIGITS]):
            assert 0 <= d < 2048
            n = n << 11 | d
        out += [CHARS[n >> 6 * k & 63] for k in range(87)]
    s = "".join(out)
    return "\\\n  ".join(s[i:i + 130] for i in range(0, len(s), 130))


def steps(cs):
    out = []
    for c in cs:
        n = c >> 1
        out += [0, n >> 11, n & 2047] if c & 1 else [n]
    return out


def load(path):
    out = []
    for line in open(path):
        ws, qs, cs = ([int(x) for x in p.split()] for p in line.split("|"))
        assert len(ws) + len(qs) < 999, "too many digits for `digits`"
        out.append((ws, qs, cs))
    return out


def word(n):
    """The word with a number."""
    ks, xs, w = [326, 65, 16, 5, 2, 1], list(range(6)), []
    for k in ks:
        if n == 0:
            break
        w.append(xs.pop((n - 1) // k))
        n = (n - 1) % k
    return w


def head(name, imports, title, doc):
    lines = "\n".join(f"import Cleap.{m}" for m in imports)
    return f"""{lines}

/-!
# Cleap.Tests.{name}: {title} (step REP194)

{doc}
-/

namespace Cleap.Tests.REP194

"""


def main():
    ls = load(sys.argv[1])
    end = "end Cleap.Tests.REP194\n"
    out = head("REP194Lessons", ["Tests.REP194Start"], "the lessons",
               "doc/trace/REP194.md. `scripts/rep194/search.rs` found them, and nothing relies on that. Each lesson has some words and some lists with five\n"
               "fields: no table without `0, 1, 2` and one of these lists has all of the words.")
    out += "set_option maxRecDepth 1000000\n\n"
    out += f"/-- {len(ls):,} lessons. -/\nnoncomputable def lessons : List (List (List (Nat × Nat))) := lessons% \"\\\n  "
    out += text([d for ws, qs, _ in ls for d in [*ws, 0, *qs, 0]]) + "\"\n\n"
    out += "/-- The number of each, and its lists as one number. -/\nnoncomputable def data (i : Nat) : Nat := (lessonAt lessons i).1\n"
    out += "noncomputable def sets (i : Nat) : Nat := (lessonAt lessons i).2\n\n"
    n = (len(ls) + 1023) // 1024
    for g in range(n):
        out += f"theorem sets{g} : allMatch (nth [] lessons {g}) = true := by decide +kernel\n"
    out += "\n/-- **The second number has the lists of the first.** -/\n"
    out += "theorem sets_ : ∀ i, sets i = Cleap.Trace.Obs.FieldsEnv.Open.Shared.together ((course data sets).lists i) :=\n"
    out += "  sets_right (List.forall_mem_cons.mpr <| " + "".join(f"⟨sets{g}, " + ("List.forall_mem_cons.mpr <| " if g + 1 < n else "nofun") + ("\n    " if g % 4 == 3 else "") for g in range(n)) + "⟩" * n + ")\n\n" + end
    (HERE / "REP194Lessons.lean").write_text(out)
    # groups of lessons for one theorem each
    groups, n = [[0, 0]], 0
    for i, (ws, qs, cs) in enumerate(ls):
        c = len(cs) + 10 + len(qs)
        if n and n + c > COST:
            groups.append([i, 0])
            n = 0
        groups[-1][1] += 1
        n += c
    size = [sum(len(cs) for _, _, cs in ls[a:a + k]) for a, k in groups]
    parts, total, before = [[] for _ in range(PARTS)], sum(size), 0
    for g, s in enumerate(size):
        parts[min(PARTS - 1, (before + s // 2) * PARTS // total)].append(g)
        before += s
    # two rows of modules, since each takes up to 5 GB of memory and Lake would build all at once
    for p, gs in enumerate(parts):
        out = head(f"REP194Part{p}", [f"Tests.REP194Part{p - 2}" if p > 1 else "Tests.REP194Lessons"], f"certificates, part {p + 1} of {PARTS}",
                   "doc/trace/REP194.md. `scripts/rep194/search.rs` found them, and nothing relies on that. `done0` says that the first lessons follow from those\n"
                   "before them, and so on.")
        out += "set_option Elab.async false\nset_option maxRecDepth 1000000\n\n"
        for g in gs:
            a, k = groups[g]
            cert = text([d for _, _, cs in ls[a:a + k] for d in steps(cs)])
            out += f"/-- {size[g]:,} steps. -/\nnoncomputable def c{g} : List Nat := packed% \"\\\n  {cert}\"\n\n"
            out += f"theorem done{g} : (course data sets).teach {a} {k} (numbers (unpack c{g})) = true := by decide +kernel\n\n"
        (HERE / f"REP194Part{p}.lean").write_text(out + end)
    roots = [(i, word(qs[0])) for i, (ws, qs, _) in enumerate(ls) if not ws]
    out = head("REP194Search", [f"Tests.REP194Part{p}" for p in range(PARTS - 2, PARTS)] + ["Bridge.REP191Pair"], "what the certificates say",
               "doc/trace/REP194.md. **`all_told`**: all lessons hold. **`searched_none`**: 58 of them have no words, so there is no table without `0, 1, 2`\n"
               "and one of their lists.")
    out += "open Cleap.Trace.Obs.FieldsEnv Two\nopen Absent (Word)\nopen REP150 (S₆)\n\nset_option Elab.async false\nset_option maxRecDepth 100000\n\n"
    out += f"/-- **All lessons hold.** -/\ntheorem all_told : ∀ i < {len(ls)}, (course data sets).Told i :=\n  "
    for g in reversed(range(len(groups))):
        out += f"more sets_ done{g} <|" + ("\n  " if g % 5 == 0 else " ")
    out = out.rstrip() + " nofun\n\n"
    out += "/-- The lists with five fields that are refuted, each with the lesson that says so. -/\ndef roots : List (Nat × Word) := [\n  "
    rows = [f"({i}, [{', '.join(map(str, w))}])" for i, w in roots]
    out += ",\n  ".join(", ".join(rows[i:i + 5]) for i in range(0, len(rows), 5)) + "]\n\n"
    out += SEARCHED.replace("LESSONS", str(len(ls))) + end
    (HERE / "REP194Search.lean").write_text(out)
    print(len(ls), "lessons,", total, "steps,", len(groups), "theorems,", len(roots), "lists")


SEARCHED = """/-- The lists alone. -/
def searched : List Word := roots.map (·.2)

theorem roots_right : (roots.all fun r => Nat.blt r.1 LESSONS && ((course data sets).words r.1).isEmpty &&
    ((course data sets).lists r.1).any fun q => Absent.same (wordOf q) r.2) = true := by decide +kernel

/-- **There is no table for six fields that lacks just `0, 1, 2` and one of these.** -/
theorem searched_none : ∀ u ∈ searched, Refuted 3 u := fun _ hu ws S => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots_right r hr)
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h₃
  refine all_told r.1 (Nat.blt_eq.mp h₁) q hq ws ?_ fun w hw => ?_
  · show Lacks ws [[0, 1, 2], wordOf q] (List.range 6)
    rw [Absent.same_iff.mp e]; exact S
  · rw [List.isEmpty_iff.mp h₂] at hw; cases hw

"""

if __name__ == "__main__":
    main()
