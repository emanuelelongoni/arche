# usage: merge_rev.py <ticket> <slug> <run_id> <commentfile> "<gist suffix>"
import json, subprocess, sys, os
t, slug, run, cfile, gist = sys.argv[1:6]
R = '/home/user/arche'
def sh(c): print('+', c); subprocess.run(c, shell=True, check=True, cwd=R)
sh('git fetch -q origin research/wave-1 research/%s-r2 && git merge --ff-only -q origin/research/wave-1' % slug)
files = subprocess.run('git diff --name-only origin/research/wave-1...origin/research/%s-r2' % slug, shell=True, cwd=R, capture_output=True, text=True).stdout.split()
assert files == ['docs/research/%s.md' % slug], files
msg = f"""Merge the round-two revision of {slug}.md (#{t}) into the research branch

Follow-up from the first synthesis; checked by two agents (merge-check
workflow {run}) before merging.

Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01MMybRjU5g8qh2nYsstjZwq"""
open('/tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/msg.txt','w').write(msg)
sh('git merge --no-ff -q -F /tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/msg.txt origin/research/%s-r2' % slug)
# save check results
J = f'/root/.claude/projects/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/subagents/workflows/{run}/journal.jsonl'
res = [json.loads(l)['result'] for l in open(J) if json.loads(l).get('type') == 'result']
D = R + '/docs/research/synthesis/round-2-data/checks'; os.makedirs(D, exist_ok=True)
json.dump({'ticket': t, 'slug': slug, 'run': run, 'checks': res}, open(f'{D}/{slug}.json', 'w'), indent=1, ensure_ascii=False)
# index: append to the row's gist
p = R + '/docs/research/README.md'; s = open(p).read().split('\n')
for i, l in enumerate(s):
    if l.startswith('| [') and f']({slug}.md)' in l:
        cells = l.split(' | '); cells[2] = cells[2].rstrip() + ' ' + gist; s[i] = ' | '.join(cells); break
else: raise SystemExit('row not found')
open(p, 'w').write('\n'.join(s))
sh('python3 tools/validate.py >/dev/null && python3 -m pytest -q tests >/dev/null')
sh(f'git add docs/research && git commit -q -m "Index and round-two data: the revision of {slug}.md (#{t})\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\nClaude-Session: https://claude.ai/code/session_01MMybRjU5g8qh2nYsstjZwq" && git push -q origin research/wave-1')
sh(f'gh api repos/emanuelelongoni/arche/issues/{t}/comments -F body=@{cfile} --jq .html_url && gh api -X PATCH repos/emanuelelongoni/arche/issues/{t} -f state=closed -f state_reason=completed --jq .state')
