# Is the best that is known in place?

Written on 25 December 2026 by Opus 5.6. No independent review has happened. It compares the engine of `/next` with current research and with the systems in use, says what was tried here, and what cannot be had without real answers. Measurements of our own are in [evidence.md](evidence.md).

**In short.** The parts that are known to matter are there in a simple form: questions chosen for what they show, reviews at growing intervals, credit from later work for earlier work, mixing, and a map of what needs what. The machine learning that leads the benchmarks is not there and could not be: it learns from thousands of learners, and we have a handful. What was most wrong was none of this. The engine took what a reader learned here for something they had always known, and so believed that they knew the pages next to it. That is repaired.

## Part by part

| Part | The best that is known | Here |
|---|---|---|
| **Tracing what is known** | Deep models predict answers better than logistic regression or Bayesian tracing, "but not necessarily by much and not always" ([Sarsa, Leinonen and Hellas](https://arxiv.org/abs/2112.15072), abstract). They need learners: with only 8 of them the best of 28 deep models reached an AUC of 0.689, and a language model that had seen none reached 0.706; trained models caught up between 64 and 128 learners ([arXiv 2610.11135](https://arxiv.org/abs/2610.11135)). | **In place, simple.** A probability model over the map, which needs no data. The oldest idea of the field, to keep apart what was there at the start and what was learned since, was missing. **Now it is there.** |
| **Finding the edge** | Choosing each question for what it says about the frontier; ALEKS and Math Academy work so. | **In place.** |
| **When things come back** | On the reviews of 10,000 users of Anki, a network with 2.8 million numbers leads (log loss 0.319 where it predicts as a curve in time). FSRS-7, with 34 numbers fitted to each user, has 0.340, and 0.362 when it is not fitted. A moving average of the user's own successes, with nothing to fit, has 0.337 ([srs-benchmark](https://github.com/open-spaced-repetition/srs-benchmark), days apart only; read on 25 December). No trial compares such schedulers by what people remember ([arXiv 2610.10548](https://arxiv.org/abs/2610.10548), sections 6 and 7). | **In place, simple:** the same shape of curve, and fixed intervals. **Not fitted to the reader.** We tried it; see below. |
| **Credit from later work** | Math Academy lets advanced work count for what it contains and prefers reviews that settle several at once. Its author says that there are no academic studies of it ([Skycak](https://www.justinmath.com/individualized-spaced-repetition-in-hierarchical-knowledge-structures/)). | **In place**, with a quarter of an answer, as measured. Choosing reviews for it was tried and changed nothing. |
| **How hard a question is** | Learned from answers. Before there are any, language models that compare two questions at a time agree with measured difficulty at a rank correlation of about 0.73, and at up to about 0.67 when they judge one at a time (arithmetic of primary school, [arXiv 2605.18562](https://arxiv.org/abs/2605.18562)). Letting a model play a class of pupils gave correlations of 0.75 to 0.82 in American school tests ([arXiv 2601.09953](https://arxiv.org/abs/2601.09953), abstract). | **A guess:** the mark of the writer. **Needs real answers**; three to ten for each question help much. Comparing pairs with a model could come before. |
| **Mixing topics** | A large gain in school mathematics (Rohrer and others, 2020). But two large classroom experiments with defined concepts, angle relations, found no effect (Rowlandson and Simpson, *Journal for Research in Mathematics Education*, in press; we have read only what a search shows of the abstract). Our readings are full of defined concepts. | **In place, mildly**, and it should not be made stronger on this evidence. |
| **Choosing what comes next** | Learning the choice from outcomes gave 0.15 standard deviations in one trial with beginners in programming ([arXiv 2608.16907](https://arxiv.org/abs/2608.16907)). | **Rules in place of learning.** To learn it needs many readers and an outcome to measure. |

## What was tried tonight

**A speed of forgetting for each reader.** On the public answers of Junyi Academy the reader's own returns foretell the next one better than our curve alone: log loss 0.464 against 0.486. Most of that is the general level of these exercises, on which children do better than our curve says. From the best common level it is 0.442 against 0.448. Whether it is speed of forgetting or skill cannot be told apart there. In our simulation it changed nothing, not even when the engine was given each invented learner's true speed. **Not built.**

**Keeping part of what stood before a miss.** After a miss the next answer is right in 61% of the cases if nothing had stood before it, and in 80% if three good visits had (Junyi, 219,429 and 5,629 returns). But after one good answer since the miss it is 81%, still below the 85% of those with one good answer who never missed. So going back to the first interval is about right. **Not built.**

**Other orders of coming back.** What is best kept first, what is most probably held first, the shortest or the longest interval first, what most stands on first, leaving out what another review settles, up to eight a day in place of four, a third of the interval: all left the invented learners with 59.4 to 61.8 readings a month later, with a standard error of about 1. **The schedule is not what holds anybody back.**

**What was there before, and what was learned here.** This is what the simulation led to. Of readings never read and never asked about, the engine was sure of some that the learner did not have: where it said more than 90%, 9% was true. Good answers after reading a page had counted as signs of old knowledge. With the two kept apart, 86% of the proposals fit in place of 53%, and 61.6 readings are still there a month later in place of 42.4. It also holds for four kinds of learners made to break it. **Built.** The tables are in [evidence.md](evidence.md).

**Regular checks.** With this repair they add little, so they come half as often.

## What only real answers can give

- How hard each question is, and whether somebody who has a reading answers it in 93, 87 or 78% of the cases.
- How fast proofs and definitions are forgotten by adults. All that is known is about flashcards and school exercises.
- Whether a reader's own pace is worth following, and whether mixing helps here.
- Whether any of this makes somebody understand more. For that one has to try two ways with the same readers and ask something new at the end. One reader can do this for themselves, slowly; a claim about others needs others.

Each answer is stored with the probability it was given before, so none of this is lost while we wait.
