# group: c
. scripts/checks-lib.sh

# Step I15 (doc/TASK-I15.md). T1: what Lake builds again after an edit of a hidden body and of an exposed one,
# among legacy files, among modules, and with a legacy client.
python3 scripts/module_experiment.py --self-test || fail "the module experiment's rows changed (I15 T1)"

# T2: the scripts' header reader against Lean's own, on every module of the tree and on headers with each modifier.
python3 scripts/lean_header.py --self-test --lean || fail "the header reader disagrees with Lean's (I15 T2)"

# T3: a definition with a hidden body, read inside a module, is "not available", and an axiom is an axiom. With
# `import all`, and from a legacy file, the body is there. The reader is Cleap/Meta/Body.lean's own text, compiled
# as a module in a scratch project.
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fx=scripts/fixtures/module-body
mkdir "$tmp/X"
cp lean-toolchain "$tmp/"
cp "$fx/Subject.lean" "$tmp/X/"
printf 'name = "x"\n[[lean_lib]]\nname = "X"\nglobs = ["X.+"]\nleanOptions = { experimental.module = true }\n' > "$tmp/lakefile.toml"
[ "$(python3 scripts/lean_header.py Cleap/Meta/Body.lean)" = $'import Lean.AddDecl\nimport Lean.DeclarationRange' ] || fail "Cleap/Meta/Body.lean has another header (I15 T3)"
{ printf 'module\npublic import Lean.AddDecl\npublic import Lean.DeclarationRange\npublic section\n'; sed '/^import Lean\.\(AddDecl\|DeclarationRange\)$/d' Cleap/Meta/Body.lean; } > "$tmp/X/Body.lean"
{ printf 'module\npublic import X.Subject\nmeta import X.Body\npublic meta import Lean\n'; cat "$fx/reader.txt"; } > "$tmp/X/InModule.lean"
{ printf 'module\nimport all X.Subject\nmeta import X.Body\npublic meta import Lean\n'; cat "$fx/reader.txt"; } > "$tmp/X/WithAll.lean"
{ printf 'import X.Subject\nimport X.Body\nimport Lean\n'; sed 's/^meta def/def/' "$fx/reader.txt"; } > "$tmp/X/Legacy.lean"
# A project of its own: without this one's paths, and with the artifact cache off.
(cd "$tmp" && env -u LEAN_PATH -u LEAN_SRC_PATH -u LAKE_ARTIFACT_CACHE -u LAKE_CACHE_DIR lake build X) >"$tmp/build.txt" 2>&1 \
  || { cat "$tmp/build.txt" >&2; fail "the readers of I15 T3 don't build"; }
for m in InModule WithAll Legacy; do
  echo "== $m"
  (cd "$tmp" && env -u LEAN_PATH -u LEAN_SRC_PATH lake env lean -Dexperimental.module=true "X/$m.lean") | sed "s/^X[^ ]* info: //"
done > "$tmp/read.txt"
diff -u "$fx/expected.txt" "$tmp/read.txt" || fail "a body is read otherwise than expected (I15 T3)"
