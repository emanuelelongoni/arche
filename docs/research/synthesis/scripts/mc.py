import json,ast,sys
run=sys.argv[1]
ls=[json.loads(l) for l in open(f'/root/.claude/projects/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/subagents/workflows/{run}/journal.jsonl')]
for d in ls:
    if d['type']!='result': continue
    r=d['result']
    if isinstance(r,str):
        try: r=json.loads(r)
        except: r=ast.literal_eval(r)
    print('=====',r['verdict']); print('GIST',r['gist']); print('BLOCK',r['blocking_gaps'])
    for n in r['notes_for_followup']: print(' *',n[:450])
