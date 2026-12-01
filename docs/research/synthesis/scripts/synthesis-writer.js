export const meta = {
  name: 'synthesis-r1-writer',
  description: 'Write docs/research/synthesis/round-1.md from the round-one synthesis data, check it against ticket #30 and correct it',
  phases: [
    { title: 'Write', detail: 'draft round-1.md and a one-page summary' },
    { title: 'Check', detail: 'accuracy against the data, #30 criteria, plain English' },
    { title: 'Correct', detail: 'apply the checks' },
  ],
}
const D = '/home/user/arche/docs/research/synthesis/round-1-data'
const FILE = '/home/user/arche/docs/research/synthesis/round-1.md'
const SUM = '/tmp/claude-0/-home-user-arche/6803838a-3482-5353-ac6d-6b534bb13cb9/scratchpad/r1-summary.md'
const STYLE = `Plain English, short sentences, every technical term defined at first use; British spelling as in the existing reports. Refer to "the owner" by role only; no personal detail of anyone. Do not invent evidence: every statement must come from the data files or the reports they cite. Use hypothesis numbers H1-H27 and P1-P9 as the vision statement (/home/user/arche/docs/vision/vision-statement.md) and the reports do. Link reports relatively, e.g. [field A](../learning-and-memory.md). Do not touch any file other than the one you are told to write; do not commit or push.`
const DATA = `Data (all under ${D}): verdicts.json (36 verdicts, each drafted, attacked by a skeptic and revised; fields verdict, statement, sharpened_wording, basis, distinct_sources, strongest_evidence, conflicts, confidence, settle_by, objections_answered); cross.json (fields O x P crossing); followups.json (the selector's first list); followup_objections.json (the skeptic's objections to it); critic.json (the separate completeness critic); resolved.json (final_followups ranked 1-10, objection_answers, not_issued, owner_to_fetch, critic_items_for_owner_or_wave2); matrix.md (each report's bearing on each hypothesis, by script); digests/ (one per report). The reports are /home/user/arche/docs/research/*.md and the index is /home/user/arche/docs/research/README.md. The current file ${FILE} holds a skeleton with the verdict words table: keep that table.`
const FACTS = `Facts for the "How this synthesis was made" and status sections (use exactly): Round one ran from 30 November 2026 17:51 UTC to 1 December 2026 about 01:30 UTC; 18 report tickets merged (#12, #13, #14-#28 except #29, and #33), every one written on Opus 5.5; field L (#29, the owner interview) waits for the owner and is not included. Inputs were those 18 reports plus the scouting report (#10) and the first case study (#11): 20 digests, one agent each. The main synthesis workflow ran 26 agents on Opus 5.5 (4.47 million subagent tokens, about 1 hour 45 minutes): 7 verdict drafters (one per group: H1-H3, H4-H7, H8-H11, H12-H17, H18-H21, H22-H27, P1-P9), 7 skeptics, 7 revisers, one agent crossing O and P, one follow-up selector, one follow-up skeptic, one separate completeness critic, one resolver. Cost of round one at list price: reports about $2,250 (about $125 each), plus $96 for two sessions stopped on Fable and $18 for one fix session; the orchestrating session about $210 to the start of the synthesis. Only about three or four follow-ups can run before the usage allowance resets on 7 December 2026 at 17:00 UTC (it stood at 64% on 1 December 01:21 UTC); the rest run after the reset.`
const STRUCT = `Structure of round-1.md:
1. Title "# First synthesis (round one)" and a one-line status (no longer "In progress": say it is the synthesis of round one, written by the orchestrating session, ticket #30).
2. "## Summary for the owner" - at most one page (about 550 words): what the round found overall; the verdict counts; the few verdicts that matter most for the design (especially every "against in part"), what the O x P crossing concludes, the stopping test result, what follows next (follow-ups and their timing), and the owner rulings the round says are now needed. Say plainly that nothing studied the fixed audience.
3. "## Verdict words" (keep the existing table and baseline paragraph).
4. "## Verdicts at a glance" - one table: id, short name of the hypothesis (a few words, from the vision statement), verdict, confidence, the reports that carry it (short field letters with links in a legend), settle by.
5. "## Verdicts in full" - one subsection per hypothesis H1..H27 then P1..P9: the hypothesis in one line (paraphrase or quote from the vision statement), Verdict, the statement, the sharpened wording if any (as a block quote), the basis (reports and finding ids; key sources by author and year; number of distinct sources), strongest evidence, conflicts between reports, confidence, how to settle it, and a short "Skeptic's objections" line summarising how many objections were raised and the main ones accepted or rejected (full text stays in verdicts.json - say so once at the top of this section). Keep each subsection compact (about 150-300 words); do not paste the JSON.
6. "## Abstraction against individual differences (fields O and P)" - from cross.json: agreements, each conflict (O side, P side, resolution or test), the design consequence, the prototype tests, hypotheses touched.
7. "## Follow-up questions issued" - the 10 final follow-ups from resolved.json in rank order: target field (with link to its report and ticket number: A #14, B #15, C #16, D #17, E #18, F #19, G #20, H #21, I #22, J #23, K #24, M #25, N #26, O #27, P #28, judging proofs #12, exercises #13, R #33), the question in full, the findings of other fields it relies on, the hypotheses, the arm of the inclusion test, why now, and the housekeeping bundled with it. Then say which run before 7 December (ranks 1-4) and which after the reset. Then "Proposed and not issued" (from resolved not_issued, compact table) and how the skeptic's and critic's objections were settled (counts by decision and the most important ones; full list in resolved.json).
8. "## What the critic found missing" - every item of resolved.critic_items_for_owner_or_wave2, and the critic's full list (critic.json missing) compressed into a table: item, why it matters, passes inclusion test, suggested action, and what the synthesis did with it.
9. "## Sources for the owner to fetch" - resolved.owner_to_fetch as a table.
10. "## Owner rulings the round says are needed" - gather from the verdicts' settle_by fields and the critic items those that need an owner ruling, one line each with the hypotheses and the evidence on each side.
11. "## Stopping test" - the test as #30 words it ("the loop stops when a synthesis changes the verdict on no hypothesis and raises no follow-up that passes the inclusion test"); against the baseline (every item untested), 34 of 36 verdicts changed (all but H26 and H27, not examined) and 10 follow-ups pass the inclusion test, so the loop continues to a follow-up round.
12. "## How this synthesis was made" - from FACTS; the data files and what each holds; the limits (one model family throughout; verdicts rest on digests checked against the reports at disputed points; the counts of distinct sources are approximate, per the critic's bookkeeping note).`

phase('Write')
await agent(`You write the first synthesis of a research wave on how to build Archē, a platform for lifelong deep study of mathematics. Write the complete file ${FILE} (overwrite it) and, separately, a one-page summary file ${SUM} (at most about 450 words, for the description of the standing pull request: the round's headline findings, verdict counts, the three to five verdicts that matter most, the O x P conclusion, follow-ups and timing, rulings needed; it may link to docs/research/synthesis/round-1.md on branch research/wave-1 as https://github.com/emanuelelongoni/arche/blob/research/wave-1/docs/research/synthesis/round-1.md).

${DATA}

${STRUCT}

${FACTS}

${STYLE}

Read verdicts.json in full (it is large; read it in parts). Return a short note of anything in the data you found inconsistent.`, { label: 'writer', phase: 'Write' })

phase('Check')
const ISSUES = { type: 'object', properties: { issues: { type: 'array', items: { type: 'object', properties: { where: { type: 'string' }, problem: { type: 'string' }, fix: { type: 'string' }, severity: { type: 'string', enum: ['major','minor'] } }, required: ['where','problem','fix','severity'] } } }, required: ['issues'] }
const checks = await parallel([
  () => agent(`Check ${FILE} for accuracy against its data, which you must open: ${DATA} For every one of the 36 verdicts, confirm the verdict word, confidence and sharpened wording in the file match verdicts.json, and that the reports and findings named exist (spot-check at least eight findings against the reports themselves). Confirm the follow-ups match resolved.json final_followups (rank, target, question not distorted, other-field findings named). Confirm every critic item and owner-to-fetch source is present. Flag any claim not supported by the data or reports, any overstatement of confidence, any personal detail of anyone. Read-only: edit nothing. Return issues with exact fixes.`, { label: 'check:accuracy', phase: 'Check', schema: ISSUES }),
  () => agent(`Check ${FILE} and the summary ${SUM} against ticket #30's acceptance criteria and the vision statement (/home/user/arche/docs/vision/vision-statement.md, especially "What every report must meet"). Criteria of #30: a verdict on every numbered hypothesis with the reports and evidence behind it; abstraction and concreteness crossed with individual differences, saying where they conflict; follow-up questions listed, each aimed at one field and naming findings from other fields it relies on; a separate critic's list of what is missing included; the stopping test applied and its result stated; no personal detail. Also check: the summary for the owner is at most one page and says plainly what goes against hypotheses; ${SUM} is at most about 450 words; plain English with terms defined; every hypothesis H1-H27 and P1-P9 has its own subsection; links to reports resolve to files in /home/user/arche/docs/research/. Read-only: edit nothing. Return issues with exact fixes.`, { label: 'check:criteria', phase: 'Check', schema: ISSUES }),
])
const all = checks.filter(Boolean).flatMap(c => c.issues)
log(`issues: ${all.length} (${all.filter(i => i.severity === 'major').length} major)`)

phase('Correct')
const fixed = await agent(`Apply these checks to ${FILE} and ${SUM}. For each issue, verify it against the data (${D}) or the reports; fix it if it holds, or leave the text and say why not. ${STYLE}

Issues: ${JSON.stringify(all)}

Return a list: each issue, and "fixed" or "rejected: reason".`, { label: 'correct', phase: 'Correct' })
return { issues: all, fixed }