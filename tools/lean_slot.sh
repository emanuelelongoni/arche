#!/usr/bin/env bash
# Run a Lean command when the machine has room for it. Several subagents may then work at once.
#
#   cd lean && ../tools/lean_slot.sh lake env lean Arche/Lessons/<path>.lean
#
# At most LEAN_SLOTS commands run at the same time (default: one for each core), and a command starts
# only when LEAN_MB megabytes of memory are free (default 3500). The others wait. Linux only.
set -uo pipefail
slots=${LEAN_SLOTS:-$(nproc)}
need=${LEAN_MB:-3500}
dir=${TMPDIR:-/tmp}/arche-lean-slots
mkdir -p "$dir"
while :; do
  for ((i = 0; i < slots; i++)); do
    exec 9>"$dir/$i"
    if flock -n 9; then
      # One start at a time, so that two commands do not count the same free memory.
      exec 8>"$dir/start"
      flock 8
      while [ "$(awk '/^MemAvailable/ {print int($2 / 1024)}' /proc/meminfo)" -lt "$need" ]; do sleep 2; done
      "$@" 8>&- 9>&- &
      child=$!
      trap 'kill "$child" 2>/dev/null' TERM INT
      (sleep 4) 9>&-      # let it take its memory before the next one looks
      exec 8>&-
      wait "$child"
      exit $?
    fi
  done
  sleep 1
done
