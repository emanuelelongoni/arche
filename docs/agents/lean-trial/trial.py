#!/usr/bin/env python3
"""The compiler of the trial. Every compilation goes through this file, which keeps count.

    python3 docs/agents/lean-trial/trial.py try NAME        compile work/NAME.lean (sorry is allowed); at most 30 for a piece
    python3 docs/agents/lean-trial/trial.py submit NAME STATUS "SCOPE"     check work/NAME.lean by the rules and hand it in
    python3 docs/agents/lean-trial/trial.py state           what is handed in and what is left

STATUS: complete, partial, false or not-formalisable. The first accepted `submit` of a piece only prints the second
look; the next one hands it in. A piece that is handed in stays as it is.
"""
import json,re,subprocess,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[2];MAX,MINUTES=30,50
BAD=("sorry","admit","native_decide","axiom","unsafe","implemented_by","opaque","skipKernelTC","addDecl","run_cmd","elab","#eval","IO")
LOOK='''It compiles. Before it is accepted, read it once more as a strict reviewer who has not seen your reasoning.
1. Go through the entry sentence by sentence. For each mathematical assertion name the conjunct of `main` that states it. Which has none? Add it, or say in the scope that it is missing.
2. For each conjunct: could it be true for a trivial reason, or say less than the sentence (a special case, an added hypothesis, one direction of an equivalence, a computation about a definition of your own)? Repair it.
3. Is every definition of yours what the entry means?
Then call submit again, with the improved file or the same one, and an exact scope. If something is still missing the status is partial.'''
def lean(code):
    f=HERE/f'work/.{time.time_ns()}.lean';f.write_text(code);t=time.time()
    try: r=subprocess.run(['lake','env','lean','-M','5000',str(f)],cwd=ROOT/'lean',capture_output=True,text=True,timeout=240);out=(r.returncode,(r.stdout+r.stderr).replace(str(f)+':',''))
    except subprocess.TimeoutExpired: out=(1,'time limit of 240 s reached')
    finally: f.unlink()
    return *out,time.time()-t
def record(name,**k):
    with open(HERE/'out/log.jsonl','a') as o: o.write(json.dumps(dict(name=name,time=round(time.time()),**k))+'\n')
def events(name):
    p=HERE/'out/log.jsonl';return [e for e in map(json.loads,p.read_text().splitlines() if p.exists() else []) if e['name']==name]
def main():
    names=(HERE/'names.txt').read_text().split();what=sys.argv[1] if len(sys.argv)>1 else 'state'
    if what=='state':
        done={n:json.loads((HERE/f'out/{n}.json').read_text())['status'] for n in names if (HERE/f'out/{n}.json').exists()}
        print(*(f'{s}: {n}' for n,s in done.items()),*(f'left: {n}' for n in names if n not in done),f'{len(done)} of {len(names)} handed in',sep='\n');return
    n=sys.argv[2];ev=events(n)
    if n not in names: sys.exit('no such piece')
    if (HERE/f'out/{n}.json').exists(): sys.exit('already handed in')
    w=HERE/f'work/{n}.lean';code=w.read_text() if w.exists() else ''
    tries=sum(e['what']=='try' for e in ev);late=tries>=MAX or (ev and time.time()-ev[0]['time']>60*MINUTES)
    if what=='try':
        if late: sys.exit('The checks or the time for this piece are used up. Submit what is proved, marked partial if anything is missing.')
        rc,o,s=lean(code);record(n,what='try',ok=not rc);print(f'[{s:.0f} s, check {tries+1} of {MAX}] '+('compiles.' if not rc else 'errors:')+'\n'+o[:6000]);return
    status,scope=sys.argv[3],sys.argv[4]
    if status not in('complete','partial','false','not-formalisable'): sys.exit('unknown status')
    if status in('complete','partial'):
        s=re.sub(r'/-.*?-/|--[^\n]*','',code,flags=re.S);bad=[x for x in BAD if re.search(r'(?<![\w.])'+re.escape(x)+r'\b',s)];wrong=''
        if bad: wrong='not allowed in a submission: '+', '.join(bad)
        elif set(re.findall(r'^\s*(?:public )?import (.*)',code,re.M))!={'Mathlib'}: wrong='the only import is Mathlib'
        elif not re.search(r'theorem main\b',s) or 'namespace Trial' not in s: wrong='there must be `namespace Trial` with `theorem main`'
        else:
            rc,o,_=lean(code+'\n#print axioms Trial.main\n');a=re.search(r"'Trial.main' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])",o,re.S)
            if rc: wrong='does not compile:\n'+o[:5000]
            elif not a or {x.strip() for x in (a[2] or '').split(',') if x.strip()}-{'propext','Classical.choice','Quot.sound'}: wrong='axioms: '+(a[0] if a else o[-800:])
        record(n,what='submit',ok=not wrong,status=status)
        if wrong: sys.exit(wrong)
        if not any(e['what']=='submit' and e['ok'] for e in ev): print(LOOK);return
        (HERE/f'out/{n}.lean').write_text(code)
    else: record(n,what='submit',ok=True,status=status)
    (HERE/f'out/{n}.json').write_text(json.dumps(dict(name=n,status=status,scope=scope,checks=tries,seconds=round(time.time()-ev[0]['time']) if ev else 0),indent=1,ensure_ascii=False)+'\n');print('received')
main()
