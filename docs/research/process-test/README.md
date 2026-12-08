# Process test: who should write a lesson and who should check it

Run on 8 December 2026 at the owner's request. One planned, unwritten lesson was taken through three pipelines, and the three checkers were also tried on a copy with planted errors. This is one lesson and one run of each pipeline: it can show that something happens, and it cannot rank the pipelines.

The report is not listed in the index of research reports, which only the orchestrating session edits. A first version was attacked by a second agent and rewritten; see "Objections and answers".

## Summary for the owner

**What was done.** The lesson "Fitting's theorem and the Fitting subgroup" (cluster `grp.nilpotent`, marked hard in the plan) was written twice from the same brief, once by Fable and once by Opus. The Fable draft was then attacked, fixed and attacked again with Sonnet as the checker, and separately with Opus as the checker, so that the two checkers worked on identical text. The Opus draft went through the same loop with Opus as the checker. A Fable judge, not told which lesson was which, hunted for remaining errors and scored the three results. Separately, errors were planted in a copy of the Fable draft and Sonnet, Opus and Fable each attacked it.

**What came out.**

1. **The three finished lessons are close.** The judge found no false theorem, invalid proof step or wrong answer in any of them. Scores out of 10 for correctness, explanation, false statements, exercises and format: Fable–Sonnet 8.5, 8.5, 7.5, 9, 8; Fable–Opus 9, 8.5, 7.5, 9, 7.5; Opus–Opus 9, 8, 9, 8, 8. The totals are 41.5, 41.5 and 42. The judge said "all three are close; no lesson is clearly behind", and put the two Fable lessons first only if explanation and exercises count for more than false statements.
2. **The two writers differ in style more than in quality.** The Fable draft had exercises that do not give the method away, and stronger statements. The Opus draft had better false statements (more of them, smallest witnesses proved, the failing step named each time) and a second proof with a different idea.
3. **The two drafts were billed about the same, and that parity is partly an accident.** $9.62 for the Fable draft and $9.27 for the Opus draft. About $2.90 of the Opus figure comes from two moments when the writer spent more than five minutes on one long passage, the cache expired, and its whole context was written to cache again. Without those the Opus draft would have cost about $6.50, a third less than Fable's. Whether that happens again depends on the tooling, not on the model.
4. **The writer is about three quarters of the cost of a lesson.** The two attacks together are 11% to 16%, the two fixes 11% to 12%. The whole pipelines cost $12.44 (Fable–Sonnet), $12.92 (Fable–Opus) and $12.62 (Opus–Opus).
5. **Sonnet and Opus were comparable as checkers.** On the planted copy all three checkers caught all five clear errors. On the real draft Sonnet and Opus each found something the other missed, of similar weight. Using Sonnet in place of Opus saved 48 cents on a 13-dollar lesson, with no loss measured.
6. **Each pipeline's leftovers are what its one checker did not raise.** Opus found a false remark about where finiteness is used; Sonnet did not, and the remark is still in the Fable–Sonnet lesson. Sonnet asked that a cited theorem be stated in the exact form the proof uses; Opus did not, and the judge listed that bare citation as the one unclear point of the Fable–Opus lesson (and of the Opus–Opus lesson).

**What it means for the process.**

- **Fable writing and Sonnet checking is sound on this evidence**, but it saves about 4% against Fable writing and Opus checking. The checker is the wrong place to look for savings. The writer is where the money goes: how much it re-reads, and how long the lessons are.
- **Opus writing is probably cheaper than Fable writing, by up to a third, and not clearly worse.** This run does not show the saving, for the reason in finding 3. The owner's belief that Fable explains better has weak support here: half a point on explanation and one on exercises, against a point and a half lost on false statements.
- **A second, different checker is the cheapest improvement this test points to**, though it was not run as a pipeline. One attack costs $1.00 to $1.35 and the two checkers' findings on the same draft did not overlap.
- **A reviewer from another family, such as GPT, was not tested**, because this environment cannot reach one. The test neither supports nor weakens the case for it. The copy with planted errors made here is a ready first test for any new reviewer.

**Confidence.** Low for any ranking of pipelines or writers: one lesson, one run each, a model judge of the same family as two of the writers. Moderate for the cost shares, which come from measured token counts. Low for "two checkers find more than one", which is one draft.

**Still unknown.** Whether any of this holds on a second lesson. Whether Fable at medium effort matches Opus at extra-high: effort was not set for any agent, and what the tooling applied was not observed. Opus at lower effort as a checker was not run either. Whether a GPT reviewer finds what these did not. What a mathematician would find in any of the three lessons.

**Not considered before.** Planting errors to measure a checker. Two cheap checkers of different kinds on each lesson in place of one strong one. Having the check scripts compare what the text displays, not only what the script computes (see "The computer algebra checks").

## Method

Everything ran from the head of the test-lessons branch (`e890ef8`), in a separate copy of the repository for each pipeline, so that no agent could read another's work.

| Step | Fable–Sonnet | Fable–Opus | Opus–Opus |
|---|---|---|---|
| Writer | Fable (one draft, shared by the first two columns) | the same draft | Opus |
| Attack, round 1: the whole lesson, given only the file | Sonnet | Opus | Opus |
| Fixer | Fable | Fable | Opus |
| Attack, round 2: the changed units | Sonnet | Opus | Opus |
| Fixer, round 2 | Fable | Fable | Opus |

The briefs follow steps 1 to 4 of `lessons/briefs/cluster-session.md` on the test-lessons branch. The writers were given the lesson's entry in the cluster plan ([`data/plan-entry.yaml`](data/plan-entry.yaml)) and told to read the format, the exemplar, the technique registry and the cluster list. Every agent's model was set explicitly. No agent's effort was set. No agent called a reviewer other than the ones in the table. Every lesson passed the lesson gate with its check script after each fix.

**The judge.** Fable, given the three final lessons with their Check records, attack counts and check marks removed and with the labels A, B and C. It was asked to re-derive the proofs and solutions, recompute the concrete claims, list what is still wrong, and score five things. Because the two Fable lessons differ in only six passages, it read one in full and the other through a diff. Its full judgment is [`data/judgment.md`](data/judgment.md); there A is Opus–Opus, B is Fable–Sonnet and C is Fable–Opus.

**The planted errors.** Five clear errors and one weakened step, in a copy of the Fable draft ([`data/lessons/seeded-copy-of-fable-draft.md`](data/lessons/seeded-copy-of-fable-draft.md)):

| | Unit | What was planted | Kind |
|---|---|---|---|
| A | `eg-p-cores-of-s4` | one wrong permutation in a listed Sylow 2-subgroup of $S_4$ | a concrete claim a computation settles |
| B | proof of `frattini-in-fitting` | the false inclusion $M \cap \Phi(G) \le \Phi(M)$ in place of the real argument | an invalid step in a proof |
| C | Exercise 11(b) | "not abelian" dropped, so that the statement is false for every abelian group | a false statement with a missing case in its solution |
| D | `eg-fitting-subgroups-of-ten-groups` | the quotient of $S_3 \times S_3$ by its Fitting subgroup given as $C_4$ | a wrong concrete claim |
| F | `false-fitting-monotone` | a second witness that is not a witness (a Sylow 2-subgroup of $A_4$) | a wrong witness |
| E | proof of `p-core-is-intersection-of-sylows` | "the Sylow subgroups are all conjugate, so $O_p(G)$ lies in each of them", with the explicit use of normality removed | a terse step; correct for a normal subgroup, and $O_p(G)$ was shown normal just before |

E was meant as a gap. The critic pointed out that it is a defensible step as it stands, and it is not counted as an error below.

## Results

### The planted errors

| Checker | Clear errors caught (of 5) | E | Other objections raised | Cost |
|---|---|---|---|---|
| Sonnet | A, B, C, D, F | not mentioned | one unclear citation; one vacuous dichotomy in an exercise | $0.85 |
| Opus | A, B, C, D, F | not mentioned | the finiteness remark (a real fault of the draft) | $1.08 |
| Fable | A, B, C, D, F | not mentioned | the finiteness remark | $1.64 |

No checker raised an objection that was wrong. The Fable checker was checking text written by its own family. A condensed record of the three reports is in [`data/attacks/planted-copy.md`](data/attacks/planted-copy.md); the full transcripts were not kept.

### The real draft

Round 1 on the Fable draft:

- **Opus: one error, one nit.** The error: the lesson said finiteness is used in one part only of the main theorem, while its own proof of another part compared orders, and a further part fails for infinite groups. It sits in a remark, not in a proof. The Fable and Opus checkers of the planted copy found the same fault independently.
- **Sonnet: one gap, one nit.** The gap sits in a proof step: a cited theorem ("nilpotent modulo the Frattini subgroup") is applied to a normal subgroup $M\Phi(G)$ and not to the whole group, and the lesson did not say which form of the theorem it cites. Sonnet gave the full repair. The plan does state the theorem in the form needed (`lessons/blueprint/grp.nilpotent.yaml` on the test-lessons branch: "let N be a normal subgroup of a finite group G containing Phi(G); if N/Phi(G) is nilpotent then N is nilpotent"), so the fixer made the form explicit in the proof. The nit: "two elements of order 2 generate $S_3$" is too broad as written. Sonnet did not find the finiteness fault.

In round 2 Sonnet caught that the fixer's rewording of that sentence was still too broad, and that the fixer's new explanatory sentence in the Frattini case was loose; the judge later flagged the same loose sentence.

Round 1 on the Opus draft, by Opus: one error (a false "only if" in a solution), one gap (a proof leaned on a theorem of the next lesson), two unclear remarks. All four were accepted and fixed.

One episode in the Fable–Opus pipeline shows the loop's limits. The Opus checker's round-1 proposal said that two parts of the theorem "still hold" for infinite groups; the fixer accepted it. In round 2 the same checker noticed that one clause of those parts concerns a subgroup the lesson defines only for finite groups, and proposed a patch. The fixer judged the patch false, narrowed the remark instead, and recorded that its reason leans on a deep result it had not checked. The judge marked the resulting paragraph down for length.

The objections are in [`data/attacks/`](data/attacks/), and each final lesson's Check record gives the answers.

### What the judge found left over

| Lesson | Errors | Gaps | Unclear | Nits |
|---|---:|---:|---:|---:|
| Fable–Sonnet | 1 (the finiteness remark) | 0 | 0 | 4 |
| Fable–Opus | 0 | 0 | 1 (the bare citation) | 4 |
| Opus–Opus | 0 | 0 | 2 (the same bare citation; one remark with no precise meaning) | 4 |

Between the two Fable lessons the judge leaned "by a hair" to Fable–Sonnet for a reader, because the point Sonnet had clarified sits inside a proof step, and to Fable–Opus for a checker; it did not think the difference real enough to act on.

### Cost

Prices per million tokens are from the Claude API reference bundled with the tooling (cached 3 November 2026): input and output $8 and $40 for Fable 5.2, $4 and $20 for Opus 5.5, $2 and $10 for Sonnet 5.5; cache reads $0.20, $0.20 and $0.10. Cache writes are costed at 1.25 times the input price; the usage records show every one went to the five-minute cache. Token counts and durations are in [`data/usage.json`](data/usage.json). Under a subscription the same work draws on usage limits, not dollars, and the shares need not be the same. The cost of the session that ran the test is not included.

| Step | Fable–Sonnet | Fable–Opus | Opus–Opus |
|---|---:|---:|---:|
| Writer | $9.62 | $9.62 | $9.27 |
| Attack 1 | $1.03 | $1.25 | $1.35 |
| Fix 1 | $1.00 | $0.82 | $0.91 |
| Attack 2 | $0.29 | $0.55 | $0.64 |
| Fix 2 | $0.50 | $0.68 | $0.45 |
| **Total** | **$12.44** | **$12.92** | **$12.62** |
| Output tokens | 222,000 | 202,000 | 239,000 |
| Writer's time | 23 minutes | 23 minutes | 26 minutes |

The Opus writer wrote 176,000 output tokens and 924,000 tokens of cache; the Fable writer 148,000 and 282,000. Of the Opus writer's cache writes, 580,000 tokens are two full rewrites of its context, each straight after a single turn of more than 40,000 output tokens during which the five-minute cache expired. Output and cache reads alone come to $6.80 for Fable and $4.65 for Opus. Sonnet as a checker is not much cheaper than Opus in practice: it wrote 53,000 output tokens on the first attack where Opus wrote 33,000. The judge cost $3.30 and the three checks of the planted copy $3.57.

## The computer algebra checks

The owner asked whether a computer algebra system checks the work without spending tokens. On the test-lessons branch:

- **Yes, in part.** Each lesson has a Python script that asserts its concrete claims with `sympy` (permutation groups, orders, subgroups). There are 206 of them. Running them costs no tokens; writing them does.
- **They are not run automatically.** The workflow on the pull request checks the older graph, the Lean anchors and the site. The lesson gate and the scripts run only by hand.
- **They check the script, not the text.** A script recomputes a fact and asserts it; nothing ties the assertion to what the lesson displays. Two checkers noted that planted error A, a wrong permutation in a displayed list, is of a kind the script does not look at. The script was not re-run on the planted copy, so this is their reading and ours, not a test.
- **They cannot reach proofs.** In the Fable draft here every definition, theorem and proof is unchecked by script; the Opus draft tests its theorems on small cases and does not claim the mark for that. Only examples, witnesses and computed exercises are covered. Lean is not used for lessons.
- **`sympy` is weak for group theory.** It has no library of small groups, so a claim like "no group of order less than 24 is a witness" is argued in prose. GAP would settle such claims by enumeration.

## What this bears on

- **H10** (content is validated, checked and reviewed) and the proposal that content has three visible states. By the cluster READMEs' account, the lessons of the test-lessons branch were attacked by the writer's own model. Here a second model of the same family found a different fault in the same draft, so "attacked" by one checker is one reading, not a sweep.
- **H8** (who or what produced a proof does not matter). On this lesson the writer's family changed the style of the result more than its correctness.

## Grading of the evidence

Everything here is our own experiment on models, with no people studied.

| Claim | Kind of evidence | Strength |
|---|---|---|
| Cost shares by step | measured token counts, list prices | good for this lesson; the writers' cache writes differed threefold through cache expiry, so the writer's share is not safely general |
| The three finished lessons are of similar quality | one model judge, blind to pipeline, same family as two of the three writers | weak |
| Sonnet and Opus are comparable as checkers | five planted errors and one real draft | weak |
| Two checkers find more than one | one draft, one run of each; no pipeline with two checkers was run | anecdote |
| Statements about the OpenAI plugin and prices | the plugin's README, read in full; secondary reports of the price list; nothing run | as good as those pages |

Sources outside the repository: the README of OpenAI's Codex plugin for Claude Code (read on 8 December 2026) and price reports for GPT-6.2 (search results only; one result showed figures half as large, which may be batch prices).

## Objections and answers

A second agent was asked to show each finding wrong, overstated or unsupported. It raised twelve objections; ten held in full, one in part and one was answered with a source. They are in [`data/objections.md`](data/objections.md) with the answers. The largest changes: one planted "error" was withdrawn as a defensible step, and with it the claim that the checkers share a blind spot; and the claim that a cheaper checker loses findings was replaced by what the data show, that Sonnet and Opus were comparable.

## Limits

- One lesson, one run of each pipeline. Two runs of the same pipeline could differ by as much as the pipelines differ here.
- The judge is a model and shares a family with the writer of two lessons. It read one of the two Fable lessons through a diff, so that lesson's scores largely carry over from the other's. It declined to separate the three and also gave an order.
- The errors were planted by a session whose model is from one of the families tested, in a draft written by Fable. Errors that such a model thinks of may be errors that such a model finds.
- Effort was not set, and what the tooling applied was not observed.
- No pipeline with two checkers, and no reviewer from another family, was run.
- No mathematician has read any of this. All three lessons are drafts.
