# group: a
. scripts/checks-lib.sh

# 12. Step P17.3 (doc/TASK-P17.md S6, S7, T5, acceptance 3): the keys inventory as local facts.
#     T5: two branches that each add a program without keys to a different module merge their pins
#     without conflict (a scripted merge in a hermetic repository). Acceptance 3: the coverage
#     tool's check of the keys pins is non-vacuous: a pin with a wrong local reason fails.
tmp=$(mktemp -d)
(
  set -e
  cd "$tmp"
  export GIT_CONFIG_GLOBAL=/dev/null GIT_CONFIG_SYSTEM=/dev/null HOME="$tmp"
  git init -q -b base .
  git config user.email t@example.invalid
  git config user.name t
  mkdir -p Audit/pins/keys
  printf 'A.c.L: missing proof: the walk fails\n' > Audit/pins/keys/A.pin
  printf 'B.h.L: missing proof: no key lemmas: type `List.L`\n' > Audit/pins/keys/B.pin
  git add -A && git commit -qm base
  git checkout -qb one
  printf 'A.c.L: missing proof: the walk fails\nA.d.L: missing proof: a resource limit\n' > Audit/pins/keys/A.pin
  git commit -qam one
  git checkout -q base
  git checkout -qb two
  printf 'B.h.L: missing proof: no key lemmas: type `List.L`\nB.k.L: inapplicable: a query without a supply\n' > Audit/pins/keys/B.pin
  printf 'C.q.L: missing proof: the walk fails\n' > Audit/pins/keys/C.pin
  git add -A && git commit -qm two
  git merge -q --no-edit one
  grep -qx 'A.d.L: missing proof: a resource limit' Audit/pins/keys/A.pin
  grep -qx 'B.k.L: inapplicable: a query without a supply' Audit/pins/keys/B.pin
  [ -f Audit/pins/keys/C.pin ]
) || fail "two branches adding programs without keys to different modules did not merge their pins cleanly (P17 T5)"
rm -rf "$tmp"
# Acceptance 3: a copy of the pins with one keys pin's reason changed.
tmp=$(mktemp -d)
cp -r Audit/pins "$tmp/pins"
pin=$(ls "$tmp"/pins/keys/*.pin | head -1)
[ -n "$pin" ] || fail "no keys pin to doctor (P17 acceptance 3)"
sed -i '1s/: [^:]*$/: a wrong local reason/' "$pin"
set +e
out=$(lake -q exe coverage --pin-root "$tmp/pins" 2>&1)
rc=$?
set -e
[ "$rc" -eq 1 ] || fail "coverage accepted a keys pin with a wrong local reason (P17 acceptance 3)"
grep -qF "$(basename "$pin")" <<<"$out" || fail "coverage did not name the doctored keys pin (P17 acceptance 3): $out"
rm -rf "$tmp"
