"""Shortens the matrix that `matrix.sh` collects: the plain answers, then each setting's that differ from them."""
import sys

Plain = dict[tuple[str, str], str]
plain: dict[str, Plain] = {}
seen: dict[tuple[str, str], Plain] = {}
for line in open(sys.argv[1], encoding="utf-8"):
    module, setting, unit, column, answer = line.rstrip("\n").split("\t")
    answers = plain.setdefault(module, {}) if setting == "plain" else seen.setdefault((module, setting), {})
    if answers.setdefault((unit, column), answer) != answer:
        sys.exit(f"two answers in {module} for {setting}, {unit}, {column}")
for (unit, column), answer in next(iter(plain.values())).items():
    print("plain", unit, column, answer, sep="\t")
for (module, setting), answers in seen.items():
    other = [(k, a) for k, a in answers.items() if plain[module][k] != a]
    for key, answer in other:
        print(setting, *key, answer, sep="\t")
    if not other:
        print(setting, "", "", "every answer is the plain one", sep="\t")
