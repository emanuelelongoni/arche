import os
ROUND=os.environ.get("ROUND","1")
import json,glob,os,collections
D=f'docs/research/synthesis/round-{ROUND}-data/digests'
order=['scouting','case-study','learning-and-memory','proof-learning','mathematicians-accounts','philosophy-of-practice','formal-knowledge','learning-systems','measuring-understanding','ai-in-learning','motivation','neighbouring-crafts','engineering','formal-to-informal','artists-and-scholars','abstraction','individual-differences','judging-proofs','exercises','teacher-and-peers']
short={'scouting':'Sc','case-study':'CS','learning-and-memory':'A','proof-learning':'B','mathematicians-accounts':'C','philosophy-of-practice':'D','formal-knowledge':'E','learning-systems':'F','measuring-understanding':'G','ai-in-learning':'H','motivation':'I','neighbouring-crafts':'J','engineering':'K','formal-to-informal':'M','artists-and-scholars':'N','abstraction':'O','individual-differences':'P','judging-proofs':'JP','exercises':'EX','teacher-and-peers':'R'}
sym={'supports':'+','sharpens':'~','against_in_part':'(-)','against':'-','mixed':'±','silent':'·'}
dig={os.path.basename(f)[:-5]:json.load(open(f)) for f in glob.glob(D+'/*.json')}
cols=[s for s in order if s in dig]
ids=[f'H{i}' for i in range(1,28)]+[f'P{i}' for i in range(1,10)]
out=['| Hyp. | '+' | '.join(short[c] for c in cols)+' | for | sharpen | against (incl. in part) | mixed | silent |','|'+'---|'*(len(cols)+6)]
for h in ids:
    cells=[];cnt=collections.Counter()
    for c in cols:
        row=[r for r in dig[c]['hypotheses'] if r['id']==h][0]
        cells.append(sym[row['bearing']]); cnt[row['bearing']]+=1
    out.append(f'| {h} | '+' | '.join(cells)+f" | {cnt['supports']} | {cnt['sharpens']} | {cnt['against']+cnt['against_in_part']} | {cnt['mixed']} | {cnt['silent']} |")
open(f'docs/research/synthesis/round-{ROUND}-data/matrix.md','w').write(f'# Bearing of each report on each hypothesis (round {ROUND})\n'+'\nBuilt by script from the digests in `digests/`. Symbols: + supports, ~ sharpens, (-) against in part, - against, ± mixed, · silent. Columns: '+', '.join(f"{short[c]} = {c}" for c in cols)+'.\n\n'+'\n'.join(out)+'\n')
print('\n'.join(out))
