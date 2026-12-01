# usage: merge.py <ticket> <slug> <label> <gist> <commentfile>
import sys,subprocess,re
t,slug,label,gist,cf,title=sys.argv[1:7]
R='/home/user/arche'
def sh(c): 
    r=subprocess.run(c,shell=True,cwd=R,capture_output=True,text=True)
    if r.returncode: print(r.stdout,r.stderr); sys.exit(1)
    return r.stdout
trailer="\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\nClaude-Session: https://claude.ai/code/session_01MMybRjU5g8qh2nYsstjZwq"
sh('git pull -q --ff-only origin research/wave-1 && git fetch -q origin research/%s'%slug)
msg=f"Merge the {label} report (#{t}) into the research branch\n\nChecked by the orchestrating session against #{t} and the four report\ncriteria (two checkers): merge with notes, nothing blocking. Notes for a\nfollow-up round are on #{t}."+trailer
open('/tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/msg.txt','w').write(msg)
sh('git merge --no-ff -q origin/research/%s -F /tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/msg.txt'%slug)
p=R+'/docs/research/README.md'; s=open(p).read()
lines=s.split('\n')
# insert after last report row of the first table
idx=[k for k,l in enumerate(lines) if l.startswith('| [')]
lines.insert(idx[-1]+1, f"| [{title}]({slug}.md) | #{t} | {gist} Merged 30 November 2026 after a check against #{t} (notes for follow-up on the ticket). |")
lines=[l for l in lines if not re.match(r'^\| .* \| #%s \| (running|waiting for a later batch) \|$'%t, l)]
open(p,'w').write('\n'.join(lines))
sh('python3 tools/validate.py && python3 -m pytest -q tests')
open('/tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/msg.txt','w').write(f"Index: add the {label} report"+trailer)
sh('git add docs/research/README.md && git commit -q -F /tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/msg.txt && git push -q origin research/wave-1')
sh(f'gh api repos/emanuelelongoni/arche/issues/{t}/comments -F body=@{cf} --jq .html_url')
sh(f'gh api -X PATCH repos/emanuelelongoni/arche/issues/{t} -f state=closed -f state_reason=completed --jq .state')
print(sh('git log --oneline -3'))
