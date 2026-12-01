import os
ROUND=os.environ.get("ROUND","1")
import json,ast,sys
run=sys.argv[1]
J=f'/root/.claude/projects/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/subagents/workflows/{run}/journal.jsonl'
ls=[json.loads(l) for l in open(J)]
started={d['agentId']:d['label'] for d in ls if d['type']=='started'}
for d in ls:
    if d['type']!='result': continue
    r=d['result']
    if isinstance(r,str):
        try: r=json.loads(r)
        except: r=ast.literal_eval(r)
    slug=started[d['agentId']].split(':',1)[1]
    ids=[h['id'] for h in r['hypotheses']]; assert len(set(ids))==36
    r['slug']=slug
    json.dump(r,open(f'/home/user/arche/docs/research/synthesis/round-{ROUND}-data/digests/{slug}.json','w'),indent=1,ensure_ascii=False); print('saved',slug)
