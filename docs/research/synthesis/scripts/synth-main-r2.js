export const meta = {
  name: 'synthesis-r2-main',
  description: 'Second synthesis: round-one verdicts revised on round-two evidence (with skeptic), corrections to round one, O x P crossing with skeptic, follow-ups with skeptic, separate critic, resolution',
  phases: [
    { title: 'Verdicts', detail: 'per hypothesis group: draft, attack, revise' },
    { title: 'Cross', detail: 'abstraction and concreteness crossed with individual differences, attacked and revised' },
    { title: 'Corrections', detail: 'corrections to round-one statements from the round-two checks' },
    { title: 'Follow-ups', detail: 'select, then attack against the inclusion test' },
    { title: 'Critic', detail: 'what is missing' },
    { title: 'Resolve', detail: 'final ranked follow-ups, objections answered' },
  ],
}
const R = '/home/user/arche/docs/research/synthesis/round-2-data'
const R1 = '/home/user/arche/docs/research/synthesis/round-1-data'
const SYN1 = '/home/user/arche/docs/research/synthesis/round-1.md'
const ROUND2 = `Round two revised ten reports in place, each answering one follow-up of the first synthesis (${SYN1}, section "Follow-up questions issued"): engineering.md (K), judging-proofs.md, teacher-and-peers.md (R), formal-knowledge.md (E), proof-learning.md (B), learning-and-memory.md (A), neighbouring-crafts.md (J), individual-differences.md (P), exercises.md and motivation.md (I). Each has a section headed 'Follow-up (round two)' and body changes marked '(revised in round two)'. Two checkers read each revision before it was merged; their notes, including corrections the next synthesis should make to round-one statements and suggested wording changes, are in ${R}/checks/<slug>.json (fields checks[].notes_for_followup and checks[].verdict_changes).`
const VISION = '/home/user/arche/docs/vision/vision-statement.md'
const REPORTS = 'Reports are in /home/user/arche/docs/research/*.md; the index is /home/user/arche/docs/research/README.md. Digests are in ' + R + '/digests/<slug>.json.'
const VOCAB = `Verdict words (use exactly one per item): "held" (evidence supports it as worded); "sharpened" (evidence narrows or specifies it without going against it; give the sharpened wording); "against in part" (evidence goes against a clause or reading; name it); "against" (evidence goes against it as worded); "unsettled" (evidence points both ways, or too weak to decide); "no evidence found" (reports looked and found none); "not examined" (no report set out to examine it). The baseline for this round is the verdict the first synthesis gave each item (${R1}/verdicts.json).`
const RULES = `Rules: read-only (edit, create or push nothing under /home/user/arche). Judge from the reports' evidence, not from your own memory of the literature. Count distinct studies, not reports: the same source key cited by several reports (for example self-explanation training, or the study of mathematicians disagreeing on validity) is one piece of evidence; say how many distinct sources carry each verdict. Weigh evidence by kind (controlled study > observation > expert testimony > our own inference) and by population; say plainly when nothing studied the fixed audience (adults who study proof-based mathematics for years for its own sake). Do not upgrade any report's confidence. Match studies across reports by author and year, not by source key (keys are local to each report). A report that cites another report's finding (for example a key such as A6, K1, E19 or AI16, or 'field G') adds no new evidence: count the underlying study once. Wherever a slice row has report_table_disagrees: true, open the report and decide from its text.`
const GROUPS = [
  { key: 'understanding', ids: ['H1','H2','H3'] },
  { key: 'library-a', ids: ['H4','H5','H6','H7'] },
  { key: 'library-b', ids: ['H8','H9','H10','H11'] },
  { key: 'study-a', ids: ['H12','H13','H14','H15','H16','H17'] },
  { key: 'study-b', ids: ['H18','H19','H20','H21'] },
  { key: 'profile-terms', ids: ['H22','H23','H24','H25','H26','H27'] },
  { key: 'proposals', ids: ['P1','P2','P3','P4','P5','P6','P7','P8','P9'] },
]
const VERDICT = { type: 'object', properties: {
  id: { type: 'string' },
  verdict: { type: 'string', enum: ['held','sharpened','against in part','against','unsettled','no evidence found','not examined'] },
  statement: { type: 'string', description: 'at most 120 words: what the evidence says, for the owner' },
  sharpened_wording: { type: 'string', description: 'for sharpened / against in part / against: the wording the evidence supports, or empty' },
  basis: { type: 'array', items: { type: 'object', properties: { report: { type: 'string' }, findings: { type: 'array', items: { type: 'string' } }, sources: { type: 'array', items: { type: 'string' } } }, required: ['report','findings','sources'] } },
  distinct_sources: { type: 'integer' },
  strongest_evidence: { type: 'string', description: 'kind and population of the strongest evidence' },
  conflicts: { type: 'string', description: 'where reports disagree, and how resolved; empty if none' },
  confidence: { type: 'string', enum: ['high','medium','low'] },
  settle_by: { type: 'string', description: 'research / prototype / owner ruling, or a sequence' },
  objections_answered: { type: 'string', description: 'filled only in the revision stage: each skeptic objection and how it was answered' },
  round1_verdict: { type: 'string' },
  word_changed: { type: 'boolean' },
  wording_changed: { type: 'boolean', description: 'the statement or sharpened wording changed in substance' },
  change_basis: { type: 'string', description: 'the round-two findings (report and id) that support any change; empty if none' },
}, required: ['round1_verdict','word_changed','wording_changed','change_basis','id','verdict','statement','sharpened_wording','basis','distinct_sources','strongest_evidence','conflicts','confidence','settle_by','objections_answered'] }
const GROUP_OUT = { type: 'object', properties: { verdicts: { type: 'array', items: VERDICT } }, required: ['verdicts'] }
const OBJ = { type: 'object', properties: { objections: { type: 'array', items: { type: 'object', properties: { id: { type: 'string' }, severity: { type: 'string', enum: ['major','minor'] }, objection: { type: 'string' }, evidence: { type: 'string', description: 'file:line or quote that shows it' } }, required: ['id','severity','objection','evidence'] } } }, required: ['objections'] }

phase('Verdicts')
const verdictP = pipeline(GROUPS,
  g => agent(`You revise the first synthesis's verdicts for the second synthesis of a research wave on how to build Archē, a platform for lifelong deep study of mathematics. ${RULES}

Hypotheses in your group: ${g.ids.join(', ')}. Read their text in ${VISION} (H1-H27 under "Hypotheses"; P1-P9 are the nine items under "Proposed by Claude, not yet ruled on", numbered in order). Their round-one verdicts are in ${R1}/verdicts.json (read the entries for your ids in full) and in ${SYN1} (section "Verdicts in full", including any "Added after the critic" notes). ${ROUND2} For each id, read the round-two slice ${R}/by-hypothesis/<id>.json (one row per report, rebuilt from digests of the revised reports) and every note in ${R}/checks/*.json that names the id. ${REPORTS}

Rules for revising: keep the round-one verdict word unless a named round-two finding (a finding id from a revised report's 'Follow-up (round two)' section, or a body change marked 'revised in round two') supports a different word; if you change the word, name that finding in change_basis. You may revise the statement, sharpened wording, basis, conflicts, settle_by and confidence where round-two evidence or a check's correction requires it, and you must apply the checks' corrections to round-one statements that bear on your ids. Never raise confidence on evidence read only as an abstract or snippet. If round two did the research step of a settle_by, say what remains (a prototype or an owner ruling). ${VOCAB}

Give one verdict per id, in order, with round1_verdict, word_changed, wording_changed and change_basis filled.`, { label: `verdict:${g.key}`, phase: 'Verdicts', schema: GROUP_OUT }),
  (draft, g) => { if (!draft) throw new Error('no draft for '+g.key); return agent(`You are a skeptic attacking draft verdicts of the second synthesis of a research wave, which revises the first synthesis's verdicts on round-two evidence. Try to show each verdict wrong, overstated or unsupported. ${ROUND2} ${RULES}

The draft (JSON): ${JSON.stringify(draft)}

Check each against ${R}/by-hypothesis/<id>.json and, for at least the three most consequential verdicts, against the report text at the cited findings (${REPORTS}). Look especially for: a verdict that counts the same study several times; a "held" or "sharpened" that ignores a report's "against"; an "against" resting only on inference or on another population; a sharpened wording that says more than the evidence; missing reports that bear on the item; wrong use of the verdict words (${VOCAB}); a changed verdict word not backed by a named round-two finding; an unchanged word that a round-two finding goes against; a check's correction to a round-one statement (${R}/checks/*.json) not applied; confidence raised on abstract-only evidence. Return objections only; say "none" by returning an empty list if you find nothing.`, { label: `skeptic:${g.key}`, phase: 'Verdicts', schema: OBJ }).then(o => { if (!o) throw new Error('no skeptic for '+g.key); return { draft, o } }) },
  (x, g) => agent(`Revise draft verdicts of the second synthesis of a research wave in the light of a skeptic's objections. Keep round1_verdict, word_changed, wording_changed and change_basis accurate after your revisions. ${RULES}

Draft: ${JSON.stringify(x.draft)}
Objections: ${JSON.stringify(x.o)}

For each objection, check it (open ${R}/by-hypothesis/<id>.json or the report at the cited place; ${REPORTS}); accept and correct, partly accept, or reject with a reason. Record every objection and its answer in that verdict's objections_answered field. ${VOCAB} Return the final verdicts for ${g.ids.join(', ')}.`, { label: `revise:${g.key}`, phase: 'Verdicts', schema: GROUP_OUT }),
)

const CROSS = { type: 'object', properties: {
  agreements: { type: 'array', items: { type: 'string' } },
  conflicts: { type: 'array', items: { type: 'object', properties: { conflict: { type: 'string' }, o_side: { type: 'string' }, p_side: { type: 'string' }, resolution_or_test: { type: 'string' } }, required: ['conflict','o_side','p_side','resolution_or_test'] } },
  design_consequence: { type: 'string' },
  prototype_tests: { type: 'array', items: { type: 'string' } },
  hypotheses: { type: 'array', items: { type: 'string' } },
}, required: ['agreements','conflicts','design_consequence','prototype_tests','hypotheses'] }
const crossTask = `The vision statement of Archē (${VISION}) says fields O (abstraction and concreteness: how steeply a learner should climb from examples to generalisations) and P (individual differences: whether a learner's profile should change what "optimal" means) pull against each other: "if profiles matter, the steepness of the climb may have no single answer". The first synthesis crossed the two (${R1}/cross.json; ${SYN1}, section "Abstraction against individual differences") and noted that no skeptic attacked that crossing. Since then round two revised P (individual-differences.md: defaults for a strong, self-selected audience; when defaults should fade) and A (learning-and-memory.md: free order, computed or authored lessons). ${ROUND2}

Read /home/user/arche/docs/research/abstraction.md (field O; its section 3), individual-differences.md (field P; its section 3 and its 'Follow-up (round two)' section), learning-and-memory.md's 'Follow-up (round two)' section, and the checks ${R}/checks/individual-differences.json and learning-and-memory.json. ${RULES}`
const crossP = agent(`${crossTask}

Revise the crossing: say where O and P agree, where they conflict (each side's claim and evidence, and how it could be resolved or tested), what follows for the design (a single default climb? adaptation on what?), which prototype tests would settle it, and which hypotheses this bears on by number. Say what changed since the first synthesis's crossing.`, { label: 'cross:draft', phase: 'Cross', schema: CROSS })
  .then(d => { if (!d) throw new Error('no cross draft'); return agent(`You are a skeptic attacking a crossing of two research fields. Try to show each agreement, conflict and design consequence wrong, overstated or unsupported, checking against the reports. ${crossTask}

The crossing: ${JSON.stringify(d)}

Return objections only (an empty list if none).`, { label: 'cross:skeptic', phase: 'Cross', schema: OBJ }).then(o => ({ d, o })) })
  .then(x => { if (!x || !x.o) throw new Error('no cross skeptic'); return agent(`Revise a crossing of two research fields in the light of a skeptic's objections; check each objection against the reports and accept, partly accept or reject it, recording each answer in objections_answered. ${crossTask}

Crossing: ${JSON.stringify(x.d)}
Objections: ${JSON.stringify(x.o)}`, { label: 'cross:revise', phase: 'Cross', schema: { ...CROSS, properties: { ...CROSS.properties, objections_answered: { type: 'string' }, changed_since_round_one: { type: 'string' } }, required: [...CROSS.required, 'objections_answered', 'changed_since_round_one'] } }) })

const CORR = { type: 'object', properties: { corrections: { type: 'array', items: { type: 'object', properties: { where: { type: 'string', description: 'section or hypothesis of round-1.md' }, said: { type: 'string' }, correction: { type: 'string' }, source: { type: 'string', description: 'revised report and finding, or check file' }, hypotheses: { type: 'array', items: { type: 'string' } } }, required: ['where','said','correction','source','hypotheses'] } }, corrections_to_other_reports: { type: 'array', items: { type: 'object', properties: { report: { type: 'string' }, said: { type: 'string' }, correction: { type: 'string' }, source: { type: 'string' } }, required: ['report','said','correction','source'] } } }, required: ['corrections','corrections_to_other_reports'] }
const corrP = agent(`List the corrections that round two makes to statements of the first synthesis (${SYN1}) and to unrevised reports. ${ROUND2} Read every ${R}/checks/*.json (notes_for_followup and verdict_changes) and each revised report's 'Follow-up (round two)' section where it says plainly that a round-one statement, the synthesis's working hypothesis, or another field's finding was wrong (for example misattributed results, a study size, a statistic read as an effect, a claim that something was 'not searched'). For each, verify it against the revised report and give where round-1.md says it, what it says, the correction, and its source. Separately list corrections to other reports that were not revised (for example field A's Q163 row, field C's C4, field H's AI19 and AI21), which a later revision of that report should take up. Merge duplicates. ${RULES}`, { label: 'corrections', phase: 'Corrections', schema: CORR })

const [groups, cross, corrections] = await Promise.all([verdictP, crossP, corrP])
const verdicts = groups.filter(Boolean).flatMap(g => g.verdicts)
const want = GROUPS.flatMap(g => g.ids)
const missing = want.filter(id => !verdicts.some(v => v.id === id))
log(`verdicts: ${verdicts.length} of 36; missing: ${missing.join(',') || 'none'}; cross: ${cross ? 'ok' : 'MISSING'}`)
if (missing.length || !cross || !corrections) return { incomplete: true, missing, verdicts, groups_ok: groups.map(g => !!g), cross, corrections }

phase('Follow-ups')
const FU = { type: 'object', properties: {
  followups: { type: 'array', items: { type: 'object', properties: {
    target: { type: 'string', description: 'one field letter, or "#12", "#13", "R"' },
    question: { type: 'string' },
    uses_findings_from: { type: 'array', items: { type: 'string' }, description: 'findings of OTHER fields it relies on, e.g. "G: G2", "B: B5"' },
    hypotheses: { type: 'array', items: { type: 'string' } },
    inclusion: { type: 'string', description: 'which arm of the inclusion test it passes: what is taught / in what units / how it is practised / how understanding is measured / how the library is made and trusted' },
    why_now: { type: 'string', description: 'which unsettled verdict or conflict it could move' },
    runnable_unattended: { type: 'boolean' },
    bundle_housekeeping: { type: 'string', description: 'merge-check notes for this field worth bundling into the same revision, briefly' },
    rank: { type: 'integer', description: '1 = most consequential' },
  }, required: ['rank','target','question','uses_findings_from','hypotheses','inclusion','why_now','runnable_unattended','bundle_housekeeping'] } },
  not_issued: { type: 'array', items: { type: 'object', properties: { proposal: { type: 'string' }, reason: { type: 'string' } }, required: ['proposal','reason'] } },
  owner_to_fetch: { type: 'array', items: { type: 'object', properties: { source: { type: 'string' }, reports: { type: 'array', items: { type: 'string' } }, why: { type: 'string' } }, required: ['source','reports','why'] } },
}, required: ['followups','not_issued','owner_to_fetch'] }
const fu = await agent(`You select the follow-up questions the second synthesis issues, for a third and last follow-up round (the wave allows at most three; this would be the third). Each follow-up is aimed at exactly one field's report (A-K, M, N, O, P; or the design questions #12 judging proofs, #13 exercises, R teacher and peers) and must use the findings of OTHER fields; an unattended session revises that report in place, at roughly $60-110 each. Issuing none is a valid and expected answer: the loop stops when a synthesis changes no verdict word and raises no follow-up that passes the inclusion test, and many round-two answers report that the research step is done and what remains is a prototype test or an owner ruling. A prototype test or an owner ruling is not a follow-up. ${RULES}

Inputs:
- Revised verdicts of this synthesis (JSON): ${JSON.stringify(verdicts)}
- The O x P crossing: ${JSON.stringify(cross)}
- Corrections to round one: ${JSON.stringify(corrections)}
- What round two answered and what each revision proposes next: each revised report's 'Follow-up (round two)' section and its follow-ups section; ${R}/checks/*.json; ${R}/pooled-followups-proposed.json and ${R}/pooled-questions-for-other-fields.json.
- The first synthesis's follow-ups and what was not issued: ${SYN1}, sections "Follow-up questions issued" and "Proposed and not issued".

Issue a follow-up only where reading (not a prototype, not an owner ruling) could still move a verdict word or settle a conflict between fields, and where an unattended session can reach the sources. Every follow-up must pass the vision statement's inclusion test (an answer that could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted). Housekeeping alone fails it. Rank any you issue (rank 1 = most consequential), at most 6. Put sources only the owner can fetch in owner_to_fetch (at most 20, most consequential first, merged with the first synthesis's list where still unread). Record in not_issued the main proposals you did not issue and why.`, { label: 'followups:select', phase: 'Follow-ups', schema: FU })

const FUOBJ = { type: 'object', properties: { objections: { type: 'array', items: { type: 'object', properties: { target: { type: 'string' }, objection: { type: 'string' }, recommendation: { type: 'string', enum: ['keep','reword','drop','retarget'] }, detail: { type: 'string' } }, required: ['target','objection','recommendation','detail'] } } }, required: ['objections'] }
const fuObj = await agent(`Attack a set of follow-up questions selected by the second synthesis of a research wave (for a third and last round). Argue for issuing none wherever the remaining step is a prototype or an owner ruling, or reading cannot move a verdict word. For each, test: is it aimed at exactly one field; does it use findings of other fields (named); does it pass the inclusion test of /home/user/arche/docs/vision/vision-statement.md (could its answer change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted); is it answerable by an unattended session from sources it can reach; is it really housekeeping in disguise; does it duplicate another; is a more important follow-up missing given the verdicts? ${RULES}

Follow-ups: ${JSON.stringify(fu)}
Verdicts: ${JSON.stringify(verdicts.map(v => ({ id: v.id, verdict: v.verdict, confidence: v.confidence, settle_by: v.settle_by })))}`, { label: 'followups:skeptic', phase: 'Follow-ups', schema: FUOBJ })

phase('Critic')
const CRIT = { type: 'object', properties: { still_moving: { type: 'array', items: { type: 'string' } }, missing: { type: 'array', items: { type: 'object', properties: { item: { type: 'string' }, why_it_matters: { type: 'string' }, passes_inclusion_test: { type: 'boolean' }, suggested_action: { type: 'string' } }, required: ['item','why_it_matters','passes_inclusion_test','suggested_action'] } } }, required: ['still_moving','missing'] }
const critic = await agent(`You are a separate critic of the second synthesis of a research wave. You did not write it. ${ROUND2} Look for what is missing: a hypothesis or proposal whose verdict ignores a report; a field whose findings no verdict uses; a conflict between fields not faced; a question from the first case study's 14 blocking questions (Q01, Q18, Q32, Q37, Q38, Q44, Q77, Q78, Q93, Q94, Q95, Q99, Q100, Q108; see ${R}/pooled-blocking-questions.json) that no report answered and no follow-up targets; a whole area of the vision statement no report examined (for example H26, H27, H12, H25); an important follow-up not issued; evidence about the fixed audience overlooked (${R}/pooled-fixed-audience-evidence.json); anything the owner would need that the synthesis does not say. Also note what the wave as a whole did not study at all, and list anything still moving (verdicts that changed this round, or whose evidence is still arriving), which the final synthesis must list. ${RULES}

Verdicts: ${JSON.stringify(verdicts)}
O x P crossing: ${JSON.stringify(cross)}
Corrections to round one: ${JSON.stringify(corrections)}
Follow-ups: ${JSON.stringify(fu)}
Skeptic's objections to the follow-ups: ${JSON.stringify(fuObj)}

${REPORTS} The vision statement is ${VISION}.`, { label: 'critic', phase: 'Critic', schema: CRIT })

phase('Resolve')
const RES = { type: 'object', properties: {
  final_followups: FU.properties.followups,
  objection_answers: { type: 'array', items: { type: 'object', properties: { source: { type: 'string', enum: ['skeptic','critic'] }, item: { type: 'string' }, decision: { type: 'string', enum: ['accepted','partly accepted','rejected'] }, reason: { type: 'string' } }, required: ['source','item','decision','reason'] } },
  not_issued: FU.properties.not_issued,
  owner_to_fetch: FU.properties.owner_to_fetch,
  critic_items_for_owner_or_wave2: { type: 'array', items: { type: 'string' } },
}, required: ['final_followups','objection_answers','not_issued','owner_to_fetch','critic_items_for_owner_or_wave2'] }
const resolved = await agent(`You settle the final list of follow-up questions for the second synthesis of a research wave (for a third and last round; an empty list is valid and means the loop stops if no verdict word changed), reconciling a selector's list with a skeptic's objections and a separate critic's list of what is missing. ${RULES}

Selected follow-ups: ${JSON.stringify(fu)}
Skeptic's objections: ${JSON.stringify(fuObj)}
Critic's list of what is missing: ${JSON.stringify(critic)}
Verdicts (summary): ${JSON.stringify(verdicts.map(v => ({ id: v.id, verdict: v.verdict, confidence: v.confidence, settle_by: v.settle_by })))}

Accept, partly accept or reject each objection and each critic item that proposes a follow-up, with a reason (record every one in objection_answers). Return the final list: at most 6, each aimed at exactly one field's report (A-K, M, N, O, P) or design question (#12, #13, R), each naming findings of other fields it relies on, each passing the inclusion test of ${VISION}, each runnable by an unattended session, ranked (rank 1 = most consequential). A prototype test or an owner ruling is not a follow-up. Critic items that are not follow-ups for a round-one field (whole areas no report examined, owner rulings, second-wave fields) go in critic_items_for_owner_or_wave2.`, { label: 'followups:resolve', phase: 'Resolve', schema: RES })

return { verdicts, groups_ok: groups.map(g => !!g), cross, corrections, followups: fu, followup_objections: fuObj, critic, resolved }
