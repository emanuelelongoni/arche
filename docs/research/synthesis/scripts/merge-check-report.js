export const meta = {
  name: 'merge-check-report',
  description: 'Check one finished report against its ticket and the four report criteria before merging',
  phases: [{ title: 'Check', detail: 'two checkers per report' }],
}
const r = args
const COMMON = `You are checking a finished research report before it is merged into the research branch of the repository at /home/user/arche. The report is ${r.file} on branch ${r.branch}; read it with \`git -C /home/user/arche show origin/${r.branch}:${r.file}\` (run \`git -C /home/user/arche fetch -q origin ${r.branch}\` first) and save it to a scratch file outside the repository whose name contains "${r.slug}" and your role (for example /tmp/check-${r.slug}-<role>/report.md; other checkers run at the same time on other reports, so never reuse a generic name such as report.md in a shared folder). Before relying on the saved file, confirm its first line is the title of the report for ticket #${r.ticket}. Its ticket is #${r.ticket}: read it with \`gh api repos/emanuelelongoni/arche/issues/${r.ticket} --jq .body\`. The vision statement is /home/user/arche/docs/vision/vision-statement.md; its section "What every report must meet" sets four criteria. Do not edit or push anything. Judge by what each criterion and ticket item actually asks, not a stricter bar of your own; a report may be lean. Give line numbers and quotes for every gap. Say whether a gap should block the merge (the report fails a criterion outright) or can be left for a follow-up round.`
const SCHEMA = {type:'object', properties:{
  verdict:{type:'string', enum:['merge','merge with notes','do not merge']},
  items:{type:'array', items:{type:'object', properties:{item:{type:'string'}, met:{type:'string', enum:['yes','partly','no']}, note:{type:'string'}}, required:['item','met','note']}},
  blocking_gaps:{type:'array', items:{type:'string'}},
  notes_for_followup:{type:'array', items:{type:'string'}},
  gist:{type:'string', description:'one line, under 45 words, saying what the report found, for the index'}
}, required:['verdict','items','blocking_gaps','notes_for_followup','gist']}
const A = `${COMMON}\n\nYour part: (1) every acceptance-criteria item and every "What to build" item of the ticket, including each sentence under "Added by the scouting report" and the provisional notes: is it delivered, and where? (2) the summary: at most about one page, with findings, what each means for Archē, confidence, what stays unknown, and ideas not considered; (3) findings name hypotheses by number and say where evidence goes against one; (4) the case study's questions for this report are addressed; (5) what was left out and follow-ups are stated; (6) no personal detail of the owner (grep for names, e-mail addresses, personal history; repository URLs are fine).`
const B = `${COMMON}\n\nYour part: (1) every claim tied to a source, with how it was read (read in full, in part, abstract, snippet, second-hand): sample at least 20 factual claims across the findings and check each has a source and a read label, and check the source list agrees; (2) evidence graded by kind (controlled study, observation, expert testimony, our own inference) and population; (3) a second agent attacked each finding, and every objection is answered: count objections per finding, and spot-check 6 objections marked accepted to confirm the correction appears in the body; (4) any source that matters and could not be read is flagged. For 5 of the sampled claims whose source was read in full and is open on the web, you may check the claim against the source if you can download it (curl, pdftotext); report what you find, and label how you read it.`
const out = await parallel([
  () => agent(A, {label:`coverage:${r.slug}`, phase:'Check', schema:SCHEMA}),
  () => agent(B, {label:`sources:${r.slug}`, phase:'Check', schema:SCHEMA}),
])
return out
