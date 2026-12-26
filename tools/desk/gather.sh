#!/usr/bin/env bash
# Everything that is written, in one throwaway checkout: the base branch, main and every open pull request that is not a
# draft. Builds the site there and serves it twice, on port 3100 and, for the stories of coming days, on 3101 with the
# clock nine days ahead.
#
#   tools/desk/gather.sh <new folder>
#
# The folder is for looking only: conflicts are settled roughly, and nothing in it may be pushed. web/node_modules must
# be installed in this checkout. When done: kill $(cat <folder>/desk.pids); git worktree remove --force <folder>
set -euo pipefail
here=$(cd "$(dirname "$0")/../.." && pwd) all=$1
cd "$here"
git fetch -q origin main online claude/inquiry-uniform-fibres
git worktree add -q --detach "$all" origin/claude/inquiry-uniform-fibres
branches=$(gh api 'repos/{owner}/{repo}/pulls?state=open&per_page=100' --jq '.[] | select(.draft | not) | .head.ref | select(startswith("codex/") | not)')
unions=$(mktemp) # style sheets and lists of checks grow at their ends: keep both sides
printf '%s merge=union\n' '*.css' 'web/scripts/check-pages.mjs' >"$unions"
for branch in main $branches; do
  git -C "$all" fetch -q origin "$branch"
  if ! git -C "$all" -c core.attributesFile="$unions" merge -q --no-edit -X theirs FETCH_HEAD >/dev/null; then
    # what is left is a file deleted on one side or added on both: the newer side counts
    git -C "$all" diff --name-only --diff-filter=U | while read -r f; do
      git -C "$all" checkout --theirs -- "$f" 2>/dev/null && git -C "$all" add -- "$f" || git -C "$all" rm -q --cached -- "$f"
    done
    git -C "$all" commit -q --no-edit
    echo "settled roughly: $branch"
  fi
done
# two branches that add the same step to the order of readings leave it there twice
awk '/^[^ ]/ { split("", seen) } !/^  [^ -][^:]*: / || !seen[substr($0, 1, index($0, ": "))]++' "$all/docs/proposals/levels/order.yaml" >"$unions" && cp "$unions" "$all/docs/proposals/levels/order.yaml"
cp -al "$here/web/node_modules" "$all/web/node_modules" # the bundler refuses a link to a folder elsewhere
cd "$all/web"
npm run build >"$all/desk-build.log" 2>&1 || { tail -30 "$all/desk-build.log"; exit 1; }
npx next start -p 3100 >/dev/null 2>&1 & echo $! >"$all/desk.pids"
NODE_OPTIONS="--require $here/tools/desk/later.cjs" npx next start -p 3101 >/dev/null 2>&1 & echo $! >>"$all/desk.pids"
for port in 3100 3101; do curl -s -o /dev/null --retry 30 --retry-connrefused --retry-delay 1 "localhost:$port/"; done
