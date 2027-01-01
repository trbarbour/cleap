# The parts `routes`, `clients` and `generator` keep Agda's words to themselves until a whole copy of the sources is done. So they say on
# standard error, each minute, how many modules are finished, which was the last, and which programs are at work with how much processor
# time since the last line (step CAF25). It only looks: at the files that Agda and GHC leave under $tmp, and at /proc. It ends with this
# script: killed below, or by itself when the pipe that it waits on is closed or its parent is gone.
tell() {
  local main=$1 every=$2 pid p rest now count last before=0 at work line
  local -A parent=() name=() used=() had=()
  exec >&2; set +eu
  while :; do
    read -rt "$every" _; [ $? -gt 128 ] || return 0
    parent=() name=() used=()
    for p in /proc/[0-9]*; do
      { rest=$(<"$p/stat"); } 2>/dev/null || continue
      pid=${p#/proc/}; name[$pid]=${rest#*(}; name[$pid]=${name[$pid]%)*}; read -ra rest <<<"${rest##*) }"
      parent[$pid]=${rest[1]} used[$pid]=$((rest[11] + rest[12]))
    done
    [ "${parent[$BASHPID]:-}" = "$main" ] || return 0
    work=
    for pid in "${!parent[@]}"; do
      case ${name[$pid]} in bash|find|awk) continue;; esac
      p=$pid; while [ "${p:-0}" -gt 1 ] && [ "$p" != "$main" ]; do p=${parent[$p]:-0}; done
      [ "$p" = "$main" ] || continue
      at=$(readlink "/proc/$pid/cwd" 2>/dev/null); { mapfile -d '' -t rest < "/proc/$pid/cmdline"; } 2>/dev/null || continue
      [ ${#rest[@]} -gt 0 ] || continue     # it has ended, and its parent hasn't asked for it yet
      work+="; ${name[$pid]} $(((used[$pid] - ${had[$pid]:-0}) / 100)) s in ${at#"$tmp/"}: ${rest[-1]:0:80}"
    done
    had=(); for pid in "${!used[@]}"; do had[$pid]=${used[$pid]}; done
    printf -v now '%(%s)T' -1
    read -r count last line < <(find "$tmp" -type f \( -name '*.agdai' -o -name '*.o' \) -printf '%T@ %P\n' 2>/dev/null | awk '{ n++ } $1 > t { t = $1; f = $2 } END { printf "%d %d %s\n", n, t, f }')
    printf '%.1000s\n' "progress after $SECONDS s: ${count:-0} modules finished, $((${count:-0} - before)) since the last line${line:+, the last one $((now - last)) s ago: $line}${work:-; no program at work}"
    before=${count:-0}
  done
}
