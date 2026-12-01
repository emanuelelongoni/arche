export const meta = {
  name: 'merge-check-revision',
  description: 'Check one round-two revision of a report against its follow-up question and the four report criteria before merging',
  phases: [{ title: 'Check', detail: 'two checkers per revision' }],
}
const r = args
const COMMON = `You are checking a round-two revision of a research report before it is merged into the research branch of the repository at /home/user/arche. Run \`git -C /home/user/arche fetch -q origin ${r.branch} research/wave-1\` first. The revised report is ${r.file} on branch ${r.branch}; the version before revision is the same file on origin/research/wave-1. Save both to a scratch folder outside the repository whose name contains "${r.slug}" and your role (for example /tmp/rev-${r.slug}-<role>/), and read the diff (\`git -C /home/user/arche diff origin/research/wave-1...origin/${r.branch} -- ${r.file}\`). Confirm \`git diff --stat origin/research/wave-1...origin/${r.branch}\` changes only ${r.file}. The follow-up question it answers is rank ${r.rank} in /home/user/arche/docs/research/synthesis/round-1.md ("Follow-up questions issued") and in docs/research/synthesis/round-1-data/resolved.json (final_followups); its brief is /home/user/arche/docs/research/briefs/round-2/${r.slug}.md. The vision statement is /home/user/arche/docs/vision/vision-statement.md; its section "What every report must meet" sets four criteria. Do not edit or push anything. Judge by what the follow-up and each criterion actually ask, not a stricter bar of your own; a revision may be lean. Give line numbers and quotes for every gap. Say whether a gap should block the merge (the revision fails the question or a criterion outright, or damages the report) or can be left for later.`
const SCHEMA = {type:'object', properties:{
  verdict:{type:'string', enum:['merge','merge with notes','do not merge']},
  items:{type:'array', items:{type:'object', properties:{item:{type:'string'}, met:{type:'string', enum:['yes','partly','no']}, note:{type:'string'}}, required:['item','met','note']}},
  blocking_gaps:{type:'array', items:{type:'string'}},
  notes_for_followup:{type:'array', items:{type:'string'}},
  verdict_changes:{type:'array', description:'hypotheses or proposals whose standing the revision changes, as the synthesis would judge it', items:{type:'object', properties:{id:{type:'string'}, round1_verdict:{type:'string'}, suggested:{type:'string'}, why:{type:'string'}}, required:['id','round1_verdict','suggested','why']}},
  gist:{type:'string', description:'one line, under 45 words, saying what the revision found, for the index'}
}, required:['verdict','items','blocking_gaps','notes_for_followup','verdict_changes','gist']}
const A = `${COMMON}\n\nYour part: (1) every part of the follow-up question: is it answered in the new "Follow-up (round two)" section, and where? Are the other fields' findings it relies on actually used, by id? (2) body changes are marked "(revised in round two)" and are consistent with the new section; nothing of the round-one report was lost without reason; (3) the summary is updated, still at most about one page; (4) the bundled housekeeping is done where it holds; (5) findings name hypotheses by number and say plainly where evidence goes against a hypothesis or another field; (6) no personal detail of the owner. Also say which hypothesis verdicts of round-1.md the revision would change (fill verdict_changes; empty if none).`
const B = `${COMMON}\n\nYour part: (1) every new claim tied to a source, with how it was read: sample at least 15 new or changed factual claims and check each has a source and a read label, and that the source list agrees; (2) evidence graded by kind and population; (3) a round-two attack on the new section and the body changes is recorded and every objection answered: count them, and spot-check 5 objections marked accepted to confirm the correction appears in the body; (4) sources that matter and could not be read are flagged; (5) for up to 4 new claims whose source is open on the web, download it (curl, pdftotext) and check the claim, labelling how you read it. Also fill verdict_changes if you see any (empty if none).`
const out = await parallel([
  () => agent(A, {label:`rev-coverage:${r.slug}`, phase:'Check', schema:SCHEMA}),
  () => agent(B, {label:`rev-sources:${r.slug}`, phase:'Check', schema:SCHEMA}),
])
return out
