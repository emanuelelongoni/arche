# Process test: who should write a lesson and who should check it

Run on 8 December 2026 at the owner's request. One planned, unwritten lesson was taken through three pipelines, and the three checkers were also tried on a copy with planted errors. This is one lesson and one run of each pipeline: it can show that something happens, and it cannot rank the pipelines.

The report is not listed in the index of research reports, which only the orchestrating session edits.

## Summary for the owner

**What was done.** The lesson "Fitting's theorem and the Fitting subgroup" (cluster `grp.nilpotent`, marked hard in the plan) was written twice from the same brief, once by Fable and once by Opus. The Fable draft was then attacked, fixed and attacked again with Sonnet as the checker, and separately with Opus as the checker, so that the two checkers worked on identical text. The Opus draft went through the same loop with Opus as the checker. A Fable judge, not told which lesson was which, hunted for remaining errors and scored the three results. Separately, six errors were planted in a copy of the Fable draft and Sonnet, Opus and Fable each attacked it.

**What came out.**

1. **The three finished lessons are close, and none has a false theorem, an invalid proof step or a wrong answer** that the judge could find. Scores out of 10 for correctness, explanation, false statements, exercises and format: Fable–Sonnet 8.5, 8.5, 7.5, 9, 8; Fable–Opus 9, 8.5, 7.5, 9, 7.5; Opus–Opus 9, 8, 9, 8, 8. The judge would not separate them. The Fable drafts had better exercises and stronger statements; the Opus draft had better false statements and a second proof with a different idea.
2. **The two writers cost the same.** At list prices the Fable draft cost about $9.60 and the Opus draft about $9.30. Fable's price per token is twice Opus's, but Opus used more tokens for the same lesson (176,000 output tokens against 148,000, and more re-reading).
3. **The writer is three quarters of the cost of a lesson; checking is a tenth to a seventh.** The full pipelines cost $12.44 (Fable–Sonnet), $12.92 (Fable–Opus) and $12.62 (Opus–Opus). Replacing an Opus checker with Sonnet saved 48 cents on a 13-dollar lesson.
4. **On the planted errors the three checkers were indistinguishable.** Each caught the same five of six and each missed the same one: a proof step that sounds right and silently skips the hypothesis it needs.
5. **On the real draft the two checkers found different things, and each missed what the other found.** Opus found a false remark (a claim about where finiteness is used); Sonnet did not, and that remark is still in the Fable–Sonnet lesson. Sonnet asked for a cited theorem to be stated in the exact form used; Opus did not, and the judge marked the Fable–Opus lesson down for that same omission.
6. **A fixer does not have to accept what a checker says.** In round two the Opus checker proposed a repair that was itself false, and the Fable fixer refused it with a reason and repaired the passage another way.

**What it means for the process.**

- Choosing a cheaper checker saves almost nothing and loses findings. If cost matters, the place to look is the writer: how much it re-reads, and how long the lessons are.
- Fable as writer is neither clearly better nor more expensive than Opus on this lesson. The owner's belief that Fable explains better has weak support here (half a point on explanation, a full point on exercises, a point and a half lost on false statements).
- The checkers share blind spots. All three missed the same planted error. That is the argument for a reviewer from another family, such as GPT: different mistakes, not fewer tokens. It was not tested here, because this environment has no access to it.
- Two different checkers on one draft found more than either alone, for about a dollar more.
- A copy with planted errors is a cheap test of any new checker. The one made here can be reused.

**Confidence.** Low for any ranking (one lesson, one run each, a judge from the same family as two of the writers). Moderate for the cost shares, which follow from the size of the lessons and should hold for other lessons of the same length. Moderate for "checkers of one family share blind spots", which three checkers showed on one error.

**Still unknown.** Whether any of this holds on a second lesson. Whether Fable at medium effort matches Opus at extra-high: effort was not set for any agent, so each ran at its default. Whether a GPT reviewer catches what these missed. What a mathematician would find in any of the three lessons.

**Not considered before.** Planting errors to measure a checker. Running two cheap checkers of different kinds on each lesson in place of one strong one. Having the check scripts compare what the text displays, not only what the script computes (see "The computer algebra checks").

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

**The judge.** Fable, given the three final lessons with their Check records, attack counts and check marks removed and with the labels A, B and C. It was asked to re-derive the proofs and solutions, recompute the concrete claims, list what is still wrong, and score five things. Its full judgment is [`data/judgment.md`](data/judgment.md); there A is Opus–Opus, B is Fable–Sonnet and C is Fable–Opus.

**The planted errors.** Six, in a copy of the Fable draft ([`data/lessons/seeded-copy-of-fable-draft.md`](data/lessons/seeded-copy-of-fable-draft.md)):

| | Unit | What was planted | Kind |
|---|---|---|---|
| A | `eg-p-cores-of-s4` | one wrong permutation in a listed Sylow 2-subgroup of $S_4$ | a concrete claim a computation settles |
| B | proof of `frattini-in-fitting` | the false inclusion $M \cap \Phi(G) \le \Phi(M)$ in place of the real argument | an invalid step in a proof |
| C | Exercise 11(b) | "not abelian" dropped, so that the statement is false for every abelian group | a false statement with a missing case in its solution |
| D | `eg-fitting-subgroups-of-ten-groups` | the quotient of $S_3 \times S_3$ by its Fitting subgroup given as $C_4$ | a wrong concrete claim |
| E | proof of `p-core-is-intersection-of-sylows` | "the Sylow subgroups are conjugate, so $O_p(G)$ lies in each of them", with the use of normality removed | a step that does not follow as written |
| F | `false-fitting-monotone` | a second witness that is not a witness (a Sylow 2-subgroup of $A_4$) | a wrong witness |

## Results

### The planted errors

| Checker | Caught | Missed | Other objections raised | Cost |
|---|---|---|---|---|
| Sonnet | A, B, C, D, F | E | one unclear citation, one vacuous dichotomy in an exercise; both fair | $0.85 |
| Opus | A, B, C, D, F | E | the finiteness remark (a real fault of the draft) | $1.08 |
| Fable | A, B, C, D, F | E | the finiteness remark | $1.64 |

No checker raised an objection that was wrong. E is the only planted error whose conclusion is true and whose defect is a missing reason. All three read past it.

### The real draft

Round 1 on the Fable draft:

- **Opus: one error, one nit.** The error: the lesson said finiteness is used in one part only of the main theorem, while its own proof of another part compared orders, and a further part fails outright for infinite groups. The Fable and Opus checkers of the planted copy found the same fault independently, so it is real.
- **Sonnet: one gap, one nit.** The gap: a cited theorem ("nilpotent modulo the Frattini subgroup") is applied to a normal subgroup and not to the whole group, and the lesson did not say that this is the form cited. The plan does state the theorem in that form, so nothing was false; but the judge, who did not know the history, raised the same point against both lessons that lack the clarification. Sonnet did not find the finiteness fault.

Round 1 on the Opus draft, by Opus: one error (a false "only if" in a solution), one gap (a proof leaned on a theorem of the next lesson), two unclear remarks. All four were accepted and fixed.

Round 2 produced only nits in every pipeline, with one exception worth recording: the Opus checker proposed, as a fix, that a clause about $O_p(G)$ "still holds" for infinite groups. The Fable fixer showed that this is false and narrowed the remark instead.

The objections are in [`data/attacks/`](data/attacks/), and each final lesson's Check record gives the answers.

### What the judge found left over

| Lesson | Errors | Gaps | Unclear | Nits |
|---|---:|---:|---:|---:|
| Fable–Sonnet | 1 (the finiteness remark; in a remark, not in a proof) | 0 | 0 | 4 |
| Fable–Opus | 0 | 0 | 1 (the bare citation) | 4 |
| Opus–Opus | 0 | 0 | 2 (the same bare citation; one remark with no precise meaning) | 4 |

Each leftover in the first two rows is exactly what that pipeline's checker did not raise.

### Cost

List prices per million tokens, input and output: Fable 5.2 $8 and $40, Opus 5.5 $4 and $20, Sonnet 5.5 $2 and $10; cache reads $0.20, $0.20 and $0.10. Cache writes are costed at 1.25 times the input price, which is an assumption. Token counts are in [`data/usage.json`](data/usage.json). Under a subscription the same work draws on usage limits, not dollars, and the shares need not be the same.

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

The judge cost $3.30 and the three checks of the planted copy $3.57. Sonnet as a checker is not much cheaper than Opus in practice: it wrote 53,000 output tokens on the first attack where Opus wrote 33,000.

## The computer algebra checks

The owner asked whether a computer algebra system checks the work without spending tokens. On the test-lessons branch:

- **Yes, in part.** Each lesson has a Python script that asserts its concrete claims with `sympy` (permutation groups, orders, subgroups). There are 206 of them. Running them costs no tokens; writing them does.
- **They are not run automatically.** The workflow on the pull request checks the older graph, the Lean anchors and the site. The lesson gate and the scripts run only by hand.
- **They check the script, not the text.** A script recomputes a fact and asserts it; nothing ties the assertion to what the lesson displays. Planted error A (a wrong permutation in a displayed list) would pass the script, because the script computes the Sylow subgroups itself. Two checkers pointed this out.
- **They cannot reach proofs.** In the Fable draft here every definition, theorem and proof is unchecked by script; the Opus draft tests its theorems on small cases and does not claim the mark for that. Only examples, witnesses and computed exercises are covered. Lean is not used for lessons.
- **`sympy` is weak for group theory.** It has no library of small groups, so a claim like "no group of order less than 24 is a witness" is argued in prose. GAP would settle such claims by enumeration.

## What this bears on

- **H10** (content is validated, checked and reviewed) and the proposal that content has three visible states. "Attacked" by a model of the writer's family is weaker than it reads: three such checkers shared one blind spot, and two differed on a real draft.
- **Field K** found that AI judges pass many flawed proofs. Here they passed one flawed step in six, and the one they passed was the kind a reader also passes: a true conclusion with its reason missing.
- **H8** (who or what produced a proof does not matter). On this lesson the writer's family changed the style of the result more than its correctness.

## Grading of the evidence

Everything here is our own experiment on models, with no people studied.

| Claim | Kind of evidence | Strength |
|---|---|---|
| Cost shares by step | measured token counts, list prices, one assumption on cache writes | good for lessons of this length |
| The three finished lessons are of similar quality | one model judge, blind to pipeline, same family as two of the three writers | weak |
| Checkers of one family share blind spots | three checkers, six planted errors, one lesson | suggestive |
| Two checkers find more than one | one draft, one run of each | anecdote |
| Statements about the OpenAI plugin and prices | read from the plugin's README and from secondary reports of the price list; not run | as good as those pages |

Sources outside the repository: the README of OpenAI's Codex plugin for Claude Code (read in full on 8 December 2026) and price reports for GPT-6.2 (search results only; one result showed figures half as large, which may be batch prices).

## Objections and answers

A second agent was asked to show each finding wrong, overstated or unsupported. Its objections and the answers are in [`data/objections.md`](data/objections.md), and the text above was changed where an objection held.

## Limits

- One lesson, one run of each pipeline. Two runs of the same pipeline could differ by as much as the pipelines differ here.
- The judge is a model and shares a family with the writer of two lessons. It saw two near-identical lessons, which makes them easy to recognise as a pair.
- The errors were planted by a session whose model is from one of the families tested. Errors that such a model thinks of may be errors that such a model finds.
- Effort was not controlled.
- No mathematician has read any of this. All three lessons are drafts.
