export const meta = {
  name: 'synthesis-r2-digests',
  description: 'Round-2 synthesis, stage 1: one structured digest per revised report',
  phases: [{ title: 'Digest', detail: 'one agent per report, read-only' }],
}
const IDS = [...Array.from({length:27},(_, i)=>'H'+(i+1)), ...Array.from({length:9},(_, i)=>'P'+(i+1))]
const ROW = {type:'object', properties:{
  id:{type:'string', enum: IDS},
  bearing:{type:'string', enum:['supports','sharpens','against_in_part','against','mixed','silent']},
  findings:{type:'array', items:{type:'string'}},
  note:{type:'string', description:'at most 60 words: what the report says about this hypothesis, in its own terms'},
  sources:{type:'array', items:{type:'string'}, description:'source keys (as the report cites them) that carry the bearing'},
  evidence_kind:{type:'string', description:'controlled study / observation / expert testimony / our own inference, or a mix'},
  population:{type:'string'},
  confidence:{type:'string', enum:['high','medium','low','none']},
  report_table_disagrees:{type:'boolean', description:'true if the report\'s own per-hypothesis table/section gives a different direction than its finding lines'}
}, required:['id','bearing','findings','note','sources','evidence_kind','population','confidence','report_table_disagrees']}
const SCHEMA = {type:'object', properties:{
  report:{type:'string'}, ticket:{type:'string'},
  hypotheses:{type:'array', items: ROW, minItems:36, maxItems:36},
  key_findings:{type:'array', maxItems:12, items:{type:'object', properties:{id:{type:'string'}, claim:{type:'string'}, means:{type:'string'}, confidence:{type:'string'}, sources:{type:'array', items:{type:'string'}}, evidence_kind:{type:'string'}, population:{type:'string'}}, required:['id','claim','means','confidence','sources','evidence_kind','population']}},
  followups_proposed:{type:'array', items:{type:'object', properties:{target:{type:'string', description:'field letter, or #12, #13, R'}, question:{type:'string'}, why:{type:'string'}}, required:['target','question','why']}},
  questions_for_other_fields:{type:'array', items:{type:'string'}},
  unread_critical_sources:{type:'array', items:{type:'object', properties:{key:{type:'string'}, why:{type:'string'}}, required:['key','why']}},
  blocking_questions:{type:'array', items:{type:'object', properties:{q:{type:'string', enum:['Q01','Q18','Q32','Q37','Q38','Q44','Q77','Q78','Q93','Q94','Q95','Q99','Q100','Q108']}, verdict:{type:'string', enum:['answers','in part','does not bear','not addressed']}, note:{type:'string'}}, required:['q','verdict','note']}},
  cross_field_tensions:{type:'array', items:{type:'string'}, description:'places where this report says something that may conflict with another field or with the case study'},
  fixed_audience_evidence:{type:'string', description:'what, if anything, the report found about adults who study proof-based mathematics for years for its own sake'}
}, required:['report','ticket','hypotheses','key_findings','followups_proposed','questions_for_other_fields','unread_critical_sources','blocking_questions','cross_field_tensions','fixed_audience_evidence']}
const prompt = (r) => `You are extracting a structured digest of one research report for the second synthesis of a research wave. The report was revised in round two: it has a section headed 'Follow-up (round two)' and body changes marked '(revised in round two)'; digest the report as it now stands, treating round-two findings and corrections as current, and name round-two findings by their ids. Read-only: do not edit, create or push any file in /home/user/arche.

The report: /home/user/arche/${r.file} (ticket ${r.ticket}). Read it in full with Read (offset/limit as needed). The vision statement is /home/user/arche/docs/vision/vision-statement.md: hypotheses H1 to H27 are numbered there; the nine unruled proposals are numbered P1 to P9 in the order the vision statement lists them (P1 no points/streaks/leaderboards; P2 profile from ordinary work after the entrance exam; P3 AI spent when a unit is made, not when a learner acts; P4 three visible content states; P5 a unit is one thing of exactly one kind, lesson computed; P6 every connection carries a checkable reason, "no connection is known"; P7 estimated hours choose routes, kept out of the daily view; P8 alternative formalised proofs in Archē's own Lean project; P9 gaps on learners' routes set build order).

Rules for the hypothesis rows (exactly 36: H1..H27 then P1..P9, each once):
- Take the bearing primarily from each finding's own "Bears on" / "Against" / label lines, not only from the report's summary table of hypotheses. If the report's own per-hypothesis table or section says something different from its finding lines, record the finding-line reading and set report_table_disagrees true (say how in the note).
- bearing: supports (evidence favours it as worded), sharpens (evidence narrows or specifies it without contradicting), against_in_part (evidence goes against a clause or reading), against (evidence goes against it as worded), mixed (evidence points both ways), silent (the report does not bear on it).
- findings: the report's own finding ids (e.g. "G3", "F8", "O6"); sources: the source keys the report cites for that bearing (so that a later stage can count distinct studies, not reports).
- Do not upgrade the report's confidence or invent bearings the report does not make.

Also give: up to 12 key findings (the ones the report's summary leads with); the follow-ups the report itself proposes, each with the field or ticket it targets (letters A-P, #12 judging proofs, #13 exercises, R teacher and peers); questions it raises for other fields; unread sources it flags as critical; its verdicts on the 14 blocking case-study questions (only those it addresses; others "not addressed"); cross-field tensions; and what it found about the fixed audience.`
const results = await parallel(args.map(r => () => agent(prompt(r), {label:`digest:${r.slug}`, phase:'Digest', schema:SCHEMA})))
return results.map((x,i)=> x ? {...x, slug: args[i].slug} : {slug: args[i].slug, failed:true})
