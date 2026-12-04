export const meta = {
  name: 'synthesis-r1-main',
  description: 'Round-1 synthesis: verdicts per hypothesis (with skeptic and revision), O x P crossing, follow-up selection with skeptic, completeness critic',
  phases: [
    { title: 'Verdicts', detail: 'per hypothesis group: draft, attack, revise' },
    { title: 'Cross', detail: 'abstraction and concreteness crossed with individual differences' },
    { title: 'Follow-ups', detail: 'select, then attack against the inclusion test' },
    { title: 'Critic', detail: 'what is missing' },
    { title: 'Resolve', detail: 'final ranked follow-ups, objections answered' },
  ],
}
const R = '/home/user/arche/docs/research/synthesis/round-1-data'
const VISION = '/home/user/arche/docs/vision/vision-statement.md'
const REPORTS = 'Reports are in /home/user/arche/docs/research/*.md; the index is /home/user/arche/docs/research/README.md. Digests are in ' + R + '/digests/<slug>.json.'
const VOCAB = `Verdict words (use exactly one per item): "held" (evidence supports it as worded); "sharpened" (evidence narrows or specifies it without going against it; give the sharpened wording); "against in part" (evidence goes against a clause or reading; name it); "against" (evidence goes against it as worded); "unsettled" (evidence points both ways, or too weak to decide); "no evidence found" (reports looked and found none); "not examined" (no report set out to examine it). The baseline is the vision statement of 29 November 2026, in which every item is an untested hypothesis.`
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
}, required: ['id','verdict','statement','sharpened_wording','basis','distinct_sources','strongest_evidence','conflicts','confidence','settle_by','objections_answered'] }
const GROUP_OUT = { type: 'object', properties: { verdicts: { type: 'array', items: VERDICT } }, required: ['verdicts'] }
const OBJ = { type: 'object', properties: { objections: { type: 'array', items: { type: 'object', properties: { id: { type: 'string' }, severity: { type: 'string', enum: ['major','minor'] }, objection: { type: 'string' }, evidence: { type: 'string', description: 'file:line or quote that shows it' } }, required: ['id','severity','objection','evidence'] } } }, required: ['objections'] }

phase('Verdicts')
const verdictP = pipeline(GROUPS,
  g => agent(`You write verdicts for the first synthesis of a research wave on how to build Archē, a platform for lifelong deep study of mathematics. ${RULES}

Hypotheses in your group: ${g.ids.join(', ')}. Read their text in ${VISION} (H1-H27 under "Hypotheses"; P1-P9 are the nine items under "Proposed by Claude, not yet ruled on", numbered in order). For each id, read ${R}/by-hypothesis/<id>.json: one row per report with its bearing, findings, sources, evidence kind, population and confidence (built from per-report digests; a row may be wrong, so open the report at the cited finding when a verdict turns on it). ${REPORTS}

${VOCAB}

Give one verdict per id, in order.`, { label: `verdict:${g.key}`, phase: 'Verdicts', schema: GROUP_OUT }),
  (draft, g) => { if (!draft) throw new Error('no draft for '+g.key); return agent(`You are a skeptic attacking draft verdicts of a research synthesis. Try to show each verdict wrong, overstated or unsupported. ${RULES}

The draft (JSON): ${JSON.stringify(draft)}

Check each against ${R}/by-hypothesis/<id>.json and, for at least the three most consequential verdicts, against the report text at the cited findings (${REPORTS}). Look especially for: a verdict that counts the same study several times; a "held" or "sharpened" that ignores a report's "against"; an "against" resting only on inference or on another population; a sharpened wording that says more than the evidence; missing reports that bear on the item; wrong use of the verdict words (${VOCAB}). Return objections only; say "none" by returning an empty list if you find nothing.`, { label: `skeptic:${g.key}`, phase: 'Verdicts', schema: OBJ }).then(o => { if (!o) throw new Error('no skeptic for '+g.key); return { draft, o } }) },
  (x, g) => agent(`Revise draft verdicts of a research synthesis in the light of a skeptic's objections. ${RULES}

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
const crossP = agent(`The vision statement of Archē (${VISION}) says fields O (abstraction and concreteness: how steeply a learner should climb from examples to generalisations) and P (individual differences: whether a learner's profile should change what "optimal" means) pull against each other: "if profiles matter, the steepness of the climb may have no single answer". Ticket #30 asks the first synthesis to cross the two sets of findings and say where they conflict.

Read in full /home/user/arche/docs/research/abstraction.md (field O; its section 3 is where O meets P) and /home/user/arche/docs/research/individual-differences.md (field P; its section 3 is where P meets O), and their digests in ${R}/digests/abstraction.json and individual-differences.json. Also check what fields A (learning-and-memory.md: expertise reversal, learner control) and G (measuring-understanding.md) say that bears on the crossing. ${RULES}

Say where O and P agree, where they conflict (each side's claim and evidence, and how it could be resolved or tested), what follows for the design (a single default climb? adaptation on what?), which prototype tests would settle it, and which hypotheses this bears on by number.`, { label: 'cross:O-x-P', phase: 'Cross', schema: CROSS })

const [groups, cross] = await Promise.all([verdictP, crossP])
const verdicts = groups.filter(Boolean).flatMap(g => g.verdicts)
const want = GROUPS.flatMap(g => g.ids)
const missing = want.filter(id => !verdicts.some(v => v.id === id))
log(`verdicts: ${verdicts.length} of 36; missing: ${missing.join(',') || 'none'}; cross: ${cross ? 'ok' : 'MISSING'}`)
if (missing.length || !cross) return { incomplete: true, missing, verdicts, groups_ok: groups.map(g => !!g), cross }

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
const fu = await agent(`You select the follow-up questions the first synthesis issues. Each follow-up is aimed at exactly one field's report (A-K, M, N, O, P; or the design questions #12 judging proofs, #13 exercises, R teacher and peers) and must use the findings of OTHER fields. Each will be run by an unattended session that revises that field's report in place, at a cost of roughly $50-130 each, so the cap is at most 10 follow-ups in total, and fewer is better. Only about three or four can run before the usage allowance resets on 7 December, so rank them (rank 1 = most consequential); the rest run after the reset. ${RULES}

Inputs:
- Final verdicts of this synthesis (JSON): ${JSON.stringify(verdicts)}
- The O x P crossing: ${JSON.stringify(cross)}
- What the reports proposed or asked of other fields: ${R}/pooled-followups-proposed.json, ${R}/pooled-questions-for-other-fields.json, ${R}/pooled-cross-field-tensions.json, ${R}/pooled-blocking-questions.json (the case study's 14 blocking questions, as each report answered them), ${R}/pooled-unread-critical-sources.json.
- The merge-check notes on each field are in the closing comment of its ticket: read them with \`gh api repos/emanuelelongoni/arche/issues/<n>/comments --jq '.[-1].body'\` for tickets 12-28 and 33 (field letters: A 14, B 15, C 16, D 17, E 18, F 19, G 20, H 21, I 22, J 23, K 24, M 25, N 26, O 27, P 28; R 33; #12; #13).

Three follow-ups are already committed and must be issued (reword them using the evidence):
1. To A: the unit-of-study question Q, recorded by the scouting report (docs/research/scouting.md, section 2, "Considered and not added: Q") for this synthesis to issue once A, B, J and O have reported: should the small unit the library stores (H4) also be the unit a learner studies; does the library need connecting text or long-form routes; how free should the order of study be (H14). Use B, J and O's findings.
2. To K: reconcile K's provisional ruling on what each content state may claim (engineering.md section 3) with the reports of D, H and #12 judging proofs, which were merged after K's base.
3. To R: revise the list of jobs a teacher or partner does from the reports of A, B, C, G, H, I and J, as ticket #33 says.

Select the rest to move the verdicts that are "unsettled" or rest on weak evidence, and to resolve conflicts between fields. Every follow-up must pass the vision statement's inclusion test (an answer that could change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted). Housekeeping notes (labels, flags, summary clauses) fail the test on their own: bundle them only into a field that gets a real follow-up. "Read source X in full" where X was paywalled or blocked is not runnable unattended: put such sources in owner_to_fetch (a consolidated list, at most 20, most consequential first) instead. Record in not_issued the main proposals you did not issue and why.`, { label: 'followups:select', phase: 'Follow-ups', schema: FU })

const FUOBJ = { type: 'object', properties: { objections: { type: 'array', items: { type: 'object', properties: { target: { type: 'string' }, objection: { type: 'string' }, recommendation: { type: 'string', enum: ['keep','reword','drop','retarget'] }, detail: { type: 'string' } }, required: ['target','objection','recommendation','detail'] } } }, required: ['objections'] }
const fuObj = await agent(`Attack a set of follow-up questions selected by a research synthesis. For each, test: is it aimed at exactly one field; does it use findings of other fields (named); does it pass the inclusion test of /home/user/arche/docs/vision/vision-statement.md (could its answer change what is taught, in what units, how it is practised, how understanding is measured, or how the library is made and trusted); is it answerable by an unattended session from sources it can reach; is it really housekeeping in disguise; does it duplicate another; is a more important follow-up missing given the verdicts? ${RULES}

Follow-ups: ${JSON.stringify(fu)}
Verdicts: ${JSON.stringify(verdicts.map(v => ({ id: v.id, verdict: v.verdict, confidence: v.confidence, settle_by: v.settle_by })))}`, { label: 'followups:skeptic', phase: 'Follow-ups', schema: FUOBJ })

phase('Critic')
const CRIT = { type: 'object', properties: { missing: { type: 'array', items: { type: 'object', properties: { item: { type: 'string' }, why_it_matters: { type: 'string' }, passes_inclusion_test: { type: 'boolean' }, suggested_action: { type: 'string' } }, required: ['item','why_it_matters','passes_inclusion_test','suggested_action'] } } }, required: ['missing'] }
const critic = await agent(`You are a separate critic of the first synthesis of a research wave. You did not write it. Look for what is missing: a hypothesis or proposal whose verdict ignores a report; a field whose findings no verdict uses; a conflict between fields not faced; a question from the first case study's 14 blocking questions (Q01, Q18, Q32, Q37, Q38, Q44, Q77, Q78, Q93, Q94, Q95, Q99, Q100, Q108; see ${R}/pooled-blocking-questions.json) that no report answered and no follow-up targets; a whole area of the vision statement no report examined (for example H26, H27, H12, H25); an important follow-up not issued; evidence about the fixed audience overlooked (${R}/pooled-fixed-audience-evidence.json); anything the owner would need that the synthesis does not say. Also note what the round as a whole did not study at all. ${RULES}

Verdicts: ${JSON.stringify(verdicts)}
O x P crossing: ${JSON.stringify(cross)}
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
const resolved = await agent(`You settle the final list of follow-up questions for the first synthesis of a research wave, reconciling a selector's list with a skeptic's objections and a separate critic's list of what is missing. ${RULES}

Selected follow-ups: ${JSON.stringify(fu)}
Skeptic's objections: ${JSON.stringify(fuObj)}
Critic's list of what is missing: ${JSON.stringify(critic)}
Verdicts (summary): ${JSON.stringify(verdicts.map(v => ({ id: v.id, verdict: v.verdict, confidence: v.confidence, settle_by: v.settle_by })))}

Accept, partly accept or reject each objection and each critic item that proposes a follow-up, with a reason (record every one in objection_answers). Return the final list: at most 10, each aimed at exactly one field's report (A-K, M, N, O, P) or design question (#12, #13, R), each naming findings of other fields it relies on, each passing the inclusion test of ${VISION}, each runnable by an unattended session, ranked (rank 1 = most consequential; only about three or four run before 7 December). The three committed follow-ups (Q to A, K's content-state ruling, R's revision) stay unless an objection shows one fails the inclusion test. Critic items that are not follow-ups for a round-one field (whole areas no report examined, owner rulings, second-wave fields) go in critic_items_for_owner_or_wave2.`, { label: 'followups:resolve', phase: 'Resolve', schema: RES })

return { verdicts, groups_ok: groups.map(g => !!g), cross, followups: fu, followup_objections: fuObj, critic, resolved }
