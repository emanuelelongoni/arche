import os
ROUND=os.environ.get("ROUND","1")
import json,glob,os,collections
R=f'/home/user/arche/docs/research/synthesis/round-{ROUND}-data'
dig={os.path.basename(f)[:-5]:json.load(open(f)) for f in sorted(glob.glob(R+'/digests/*.json'))}
os.makedirs(R+'/by-hypothesis',exist_ok=True)
ids=[f'H{i}' for i in range(1,28)]+[f'P{i}' for i in range(1,10)]
for h in ids:
    rows=[]
    for s,d in dig.items():
        r=[x for x in d['hypotheses'] if x['id']==h][0]
        rows.append({'report':s,'ticket':d['ticket'],**{k:v for k,v in r.items() if k!='id'}})
    json.dump({'id':h,'rows':rows},open(f'{R}/by-hypothesis/{h}.json','w'),indent=1,ensure_ascii=False)
pool={'followups_proposed':[],'questions_for_other_fields':[],'cross_field_tensions':[],'unread_critical_sources':[],'fixed_audience_evidence':[],'key_findings':[]}
bq=collections.defaultdict(list)
for s,d in dig.items():
    for k in ['followups_proposed','unread_critical_sources','key_findings']:
        for x in d[k]: pool[k].append({'report':s,**x})
    for k in ['questions_for_other_fields','cross_field_tensions']:
        for x in d[k]: pool[k].append({'report':s,'text':x})
    pool['fixed_audience_evidence'].append({'report':s,'text':d['fixed_audience_evidence']})
    for x in d['blocking_questions']:
        if x['verdict']!='not addressed': bq[x['q']].append({'report':s,**x})
pool['blocking_questions']=dict(bq)
for k,v in pool.items(): json.dump(v,open(f'{R}/pooled-{k.replace("_","-")}.json','w'),indent=1,ensure_ascii=False)
print(len(dig),'digests;', {k:len(v) for k,v in pool.items()})
