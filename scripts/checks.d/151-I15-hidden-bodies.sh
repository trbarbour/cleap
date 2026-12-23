# group: c
. scripts/checks-lib.sh

# Step I15.3 (doc/TASK-I15.md N5, N7): what the tree's files with a `module` header hide stays hidden, and the check
# sees each way it could fail. What a client sees of the converted group is Cleap/Tests/I15Client.lean (T4).
python3 scripts/module_files.py || fail "a file with a \`module\` header breaks a rule of I15 (CH2)"

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/.lake/build/lib/lean"
bodies_case() {  # $1: case, $2: exit code, $3: text the output must contain (standard input: the module)
  local out rc
  cat > "$tmp/M.lean"
  lean -Dexperimental.module=true --root="$tmp" -o "$tmp/.lake/build/lib/lean/M.olean" "$tmp/M.lean" || fail "I15 $1: the case doesn't compile"
  set +e
  out=$(python3 scripts/module_files.py "$tmp" 2>&1)
  rc=$?
  set -e
  [ "$rc" -eq "$2" ] || fail "I15 $1: exited with $rc, expected $2: $out"
  grep -qF "$3" <<<"$out" || fail "I15 $1: the output does not say \"$3\": $out"
}
def='public def f (n : Nat) : Nat := n * 2'
bodies_case own-lemma 0 "1 files" <<EOF
module
$def
private theorem f_def (n : Nat) : f n = n * 2 := rfl
public theorem f_zero : f 0 = 0 := by simp [f_def]
EOF
bodies_case leak 1 "M.olean: _private.M.0.f.eq_1" <<EOF
module
$def
public theorem f_zero : f 0 = 0 := by simp [f]
EOF
bodies_case private-leak 1 "helper.eq_1" <<EOF
module
private def helper (n : Nat) : Nat := n * 2
public theorem zero : 0 = 0 := by have : helper 0 = 0 := by simp [helper]
                                  rfl
EOF
bodies_case exposed 0 "1 files" <<EOF
module
@[expose] $def
public theorem f_zero : f 0 = 0 := by simp [f]
EOF
bodies_case reader 1 "reads bodies inside a module" <<EOF
module
public import Lean.Declaration
public def hasBody (c : Lean.ConstantInfo) : Bool := c.value?.isSome
EOF
bodies_case import-all 1 "without a comment" <<EOF
module
import all Init.Data.Nat.Basic
$def
EOF
bodies_case import-all-reason 0 "1 files" <<EOF
module
-- For the proof of \`f\`.
import all Init.Data.Nat.Basic
$def
EOF
