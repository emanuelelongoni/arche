---
id: dev.phil.absent.gap.thirty-three-people
title: Can a sentence be neither true nor false?
status: draft
commission: the reading "neither" of the inquiry "absent" in docs/proposals/levels (tree philosophy), a first sample outside mathematics; see docs/proposals/philosophy/README.md
checks: dev.phil.absent.gap.thirty-three-people/checks/
mathematics: dev.phil.absent.gap.thirty-three-people/mathematics.yaml
assumes: []
---

[Thirty-three people][^people] sat down at a screen, one after another. Sentences came up, 253 in the whole task, mostly easy ones, such as "Paul McCartney was a member of The Beatles". Below every sentence there were three buttons: FALSE, CAN'T SAY and TRUE. And then there came:

> *The king of France is bald.*

[^people]: *Read.* Márta Abrusán and Kriszta Szendrői, "Experimenting with the king of France", *Semantics and Pragmatics* 6 (2013), article 10, [open here](https://doi.org/10.3765/sp.6.10). The authors report testing 33 people and leaving out one who did not finish. They do not say whether the 33 include this one. *Read* at the head of a note means that the source itself was opened. *Read through* means that somebody else reports it.

That France has no king was left to what they knew. Whether they knew it was tested with another sentence, "France has a king and he is bald".

:::write guess line
The quiz had eight sentences of this kind, about eight things that do not exist. Which button was pressed most often for this kind, do you think? And for sentences of the kind "The king of France isn't bald", at other moments of the quiz?
:::

The numbers will come soon. Until then we find out why anybody should care which button it was. Two old answers to the question of the title make different predictions, and it is worth writing them down before one looks.

## Odysseus goes ashore

In the *Odyssey* the hero comes home at last, and he sleeps through his own arrival. [Gottlob Frege used this in 1892][^odysseus]:

> "The sentence 'Odysseus was set ashore at Ithaca while sound asleep' obviously has a sense. But since it is doubtful whether the name 'Odysseus' that occurs in it has a reference, it is also doubtful whether the whole sentence has one."

[^odysseus]: *Read, and translated here.* Frege, "Über Sinn und Bedeutung" (1892), pages 32 to 34, [open here](https://archive.org/details/frege_sinn_und_bedeutung). "Der Satz „Odysseus wurde tief schlafend in Ithaka ans Land gesetzt“ hat offenbar einen Sinn. Da es aber zweifelhaft ist, ob der darin vorkommende Name „Odysseus“ eine Bedeutung habe, so ist es damit auch zweifelhaft, ob der ganze Satz eine habe."

The *reference* of a name is what it stands for. The reference of a sentence is for Frege its truth value: the True or the False. So it follows for him that, if there was no Odysseus, the sentence is perfectly understandable, and it is neither true nor false. One can follow the story with pleasure all the same.

Peter Strawson made a similar point in 1950 about what people say to one another. Suppose somebody tells you in all seriousness that the king of France is wise, and asks you whether that is true or false. [Strawson thinks][^arise] that you would say, "with some hesitation", that you do neither, and that you might add

> "that the question of whether his statement was true or false simply did not arise, because there was no such person as the King of France."

[^arise]: *Read through* Kai von Fintel, "Would You Believe It? The King of France is Back!" (2004), [open here](http://web.mit.edu/fintel/fintel-2004-kof.pdf), page 273, which quotes the passage from Strawson's "On Referring" (1950). The article itself was not found open.

Against both stands Bertrand Russell, for whom ["The king of France is bald" is plainly false](/read/dev.phil.absent.denial.two-ways-not-bald). It claims that there is one king of France and no other, and that he is bald, and the first of these claims fails.

:::pause
Is this more than a quarrel about words? One side says "false", the other "neither". About which other sentence would they have to disagree as well?
+++
Look at the *denial*. If a sentence is false, its denial is true. If a sentence is neither, then on the simplest view its denial is neither too. So one can look for a disagreement about "the king of France is not bald". But one has to be careful here. Some who accept gaps know a second "not", which makes a true sentence out of one that is neither. Then "it is not so that the king of France is bald" is true for them as it is for Russell.
:::

## What yes and no both need

One can make this precise without deciding it. We only have to allow for sentences without a truth value.

:::atom logic.descriptions.gap | Sentences with gaps
Let $\Omega$ be a set, whose elements are called *situations*. A *sentence with gaps* is a map $S : \Omega \to \{1, 0, *\}$. In the situation $w$ the sentence is *true* if $S(w) = 1$, *false* if $S(w) = 0$, and *neither* if $S(w) = *$. If the value $*$ does not occur, $S$ *has no gap*.

*The denial* $\overline S$ is false where $S$ is true, true where $S$ is false, and neither where $S$ is neither.

Let $P \subseteq \Omega$ be the set of the situations in which some condition holds. The sentence $S$ *presupposes* $P$ if $S(w) \ne *$ holds only for $w \in P$.
:::

[A sentence with gaps][^regions] may still turn out to have none. So nobody is asked to believe in gaps by reading this definition. "The king of France is bald", as Strawson hears it, presupposes that there is a king of France.

[^regions]: ![regions]
  All situations. The sentence $S$ presupposes $P$: outside $P$ it is neither true nor false, and so is its denial. Here it has a value everywhere in $P$, but there might be gaps in $P$ as well.

There is a test that one can do by ear. Say the sentence, and then say its denial. What follows from the one, and also from the other?

:::atom logic.descriptions.presupposed | What both yes and no require
Let $\Omega$ be a set of situations, $S$ a sentence with gaps and $P \subseteq \Omega$.

(a) $S$ presupposes $P$ if and only if $P$ holds in every situation in which $S$ is true and in every situation in which $\overline S$ is true.

(b) If $S$ has no gap and presupposes $P$, then $P = \Omega$.

(c) If $P \ne \Omega$, then every sentence that presupposes $P$ is neither true nor false in every situation outside $P$. For every $P$ and every way to give each situation in $P$ the value $1$ or $0$ there is exactly one sentence that presupposes $P$ and has these values in $P$.
:::

*Proof.* That $S(w) \ne *$ means that $S$ is true in $w$ or $\overline S$ is. So (a) is only the definition in other words. If $S$ has no gap, this is the case in every situation, and then every situation is in $P$. This is (b). Outside $P$ the value cannot be $1$ or $0$, so it is $*$. Whoever knows the values in $P$ knows them all, and the map with these values in $P$ and $*$ outside presupposes $P$. This is (c). $\blacksquare$

Three lines of proof, and yet (b) goes to the root of the quarrel. "The king of France is bald" seems to require a king. "The king of France is not bald" seems to require one too. Suppose that your ear is right about both. There are situations without a king, for instance ours. If the second sentence is the denial of the first, then by (a) the first presupposes that there is a king. If it also had no gap, then by (b) there would be a king in every situation. So at least one of two things must be the case:

- **the sentence has a gap**, or
- **the second sentence, as you heard it, is not the denial of the first.**

The first is the way of Frege and Strawson. The second is Russell's: what you heard as a denial is a claim of its own, "there is exactly one king, and he is not bald". Its competitor, "it is not so that there is exactly one king and he is bald", requires no king at all.

:::pause
So does the theorem decide between them?
+++
No. It says that at least one of the two must be right *if* your ear is right about both sentences, and it does not say which one. What it rules out is the comfortable answer that every sentence is true or false, that the second sentence is the denial of the first, and that both need a king.
:::

::drills gaps

## Three buttons

Now back to the screen. CAN'T SAY was meant, by the instructions, for the case that "you cannot decide". Let us take each theory in its simplest form, without any additions, and assume that whoever finds a sentence neither true nor false presses CAN'T SAY. What does each theory predict?

:::pause
You press TRUE for what is true and FALSE for what is false. If a sentence is neither, you press CAN'T SAY. What should happen with sentences like "The king of France is bald" and "The king of France isn't bald", if Strawson is right? And if Russell is right?
+++
If Strawson is right, CAN'T SAY for both.

If Russell is right, FALSE for the first. For the second it depends on what one hears: FALSE if "not" belongs only to "bald", and TRUE if it denies the whole. The two may be mixed. But nobody should press CAN'T SAY.
:::

The experiment had eight phrases that fit nothing, among them "the Pope's wife", "the volcanoes of Kent" and "the Belgian rainforest". (For the plural, Russell's "exactly one" becomes "at least one": there are volcanoes of Kent, and all of them are so.) The table gives [the percentages that the article reports for each kind of sentence][^counted], and the king as the example of each kind. It does not say how the answers to a single sentence were spread. The largest number of a line is in bold.

| | true | can't say | false |
|:--|--:|--:|--:|
| … is bald. | 3.1 | 19.1 | **77.8** |
| … isn't bald. | 21.3 | 33.9 | **44.9** |
| … is not on a state visit to Australia this week. | **45.6** | 28.0 | 26.4 |
| … is not married to Carla Bruni. | **71.8** | 9.7 | 18.5 |

[^counted]: ![answers]
  *Counted.* Percentages reported for each kind, from table 3 of the article. Dark: true. Shaded: can't say. White: false. From above: bald, not bald, not on a visit, not married. Each kind had seven sentences more, about other things that do not exist. The article tested eleven kinds, and four are shown here.

:::recall guess

:::pause
Which of the four lines is most difficult for the simple form of Strawson's theory? Which is most difficult for the simple form of Russell's?
+++
For Strawson's every line is difficult, since CAN'T SAY is the most frequent answer in none. If one measures by the share of answers that go against the prediction, the last is the hardest, with more than ninety percent. The first follows, with about eighty.

For Russell's every CAN'T SAY is one too many, and the second line has the most: a third of the answers, though such a sentence is false in one reading and true in the other. And why should TRUE rise so much from the second line to the last? These three kinds all say of something that does not exist that it is *not* so. With the king, they say that he is not bald, not on a visit, not married to Carla Bruni.
:::

So neither theory gets through in its simplest form: there are too many FALSE for the one, and too many CAN'T SAY for the other. This is the moment at which one learns something about theories. **An experiment does not meet a theory alone.** It meets the theory together with assumptions about what people do when they press a button. If a prediction fails, one may give up the theory or an assumption.

::drills buttons

## What each side can say

Here is what the two sides have to add, and what the authors of the experiment think of it.

**For Russell.** The first line is mostly as it should be. The mixed answers in the second line might come from people who are uncertain how far "not" reaches. Carla Bruni was the wife of Nicolas Sarkozy, then president of France. If knowing this makes the wide reading more natural, the numbers in the last line fit as well. This is an addition, and it does not follow from the theory. [The authors find such an account][^russellian] "compatible with a significant part" of the results, and some results for sentences in another word order "still somewhat puzzling".

[^russellian]: *Read.* Abrusán and Szendrői, pages 24 to 26. The puzzling sentences begin with a phrase that is taken up again: "The king of France, he wasn't invited to have dinner with Sarkozy", and "Sarkozy, he wasn't invited to have dinner with the king of France".

**For Strawson.** We do not know what people meant when they pressed FALSE. Perhaps it was "I do not accept this". [So the authors say][^reject] that the first line is "not necessarily a fatal blow". But then, we may ask, why is the second line not mostly FALSE as well? This side needs an addition too. For instance, "not" may sometimes cancel the presupposition, so that one hears "it is not so that there is a king and he is bald", and this is true.

Strawson himself had noticed in 1954 that some sentences that mention the king sound simply false. He imagines that he boasts of a friend, who went for a drive with the king of France. [Somebody might say][^drive] that this at least is false, "for there's no such person". In this example, says Strawson, the existence of a king was not a presupposition of the whole discussion, as that of the friend was. One may take him to mean that this sentence does not presuppose a king.

[^reject]: *Read.* Pages 26 to 28, also for the two uses of "not", which the authors describe in the terms of later theories. They add a possibility that goes further: that people have no reliable feeling at all for the difference between "false" and "no truth value". Then the experiment would have tested something that cannot be tested, and theories that rest on such feelings would be in trouble as well.

[^drive]: *Read through* von Fintel, pages 275 and 277, who quotes Strawson (1954).

Kai von Fintel says that he disagrees with Strawson here. For him the sentence does presuppose a king. Why, then, does it sound false? [He proposes][^fallback] that people do not stop when they meet a sentence without a truth value. They fall back on a second question: can I reject it without having to talk about the king? With whom a certain friend went for a drive is something that one could find out about the friend. Then one says "false". About the hair of the king there is no such foothold, and one feels uneasy. In his view both sentences have no truth value, and we hear a difference all the same. The authors of the experiment carried his proposal over to sentences with "not", and there it held: the kind for which the visit to Australia stands got a larger share of answers TRUE than the kind for which "isn't bald" stands. Among the kinds without "not", such as "The king of France is bald" and "The king of France is on a state visit to Australia this week", the authors found none of the predicted differences.

[^fallback]: *Read.* Von Fintel, pages 269 and 295. Peter Lasersohn had made a similar proposal in 1993. For him one has to know something that excludes the sentence, and for von Fintel it is enough that one *could* find out. The marriage to Carla Bruni and the visit to Australia were chosen to test these two. Neither proposal had been made for sentences with "not". There the authors compared the shares of TRUE. The kinds with a visit and with a marriage both got significantly more than "isn't bald". They write "that von Fintel's predictions were borne out", and that the marriage "supports Lasersohn's theory".

**There is also a way between the two.** One can keep Russell's truth values and explain the uneasiness by the rules of conversation. Whoever says "the king of France is bald" behaves as if it were settled that there is a king, and it is not. So we protest before we come to the question whether it is true. [Wilfrid Sellars][^sellars] answered Strawson in this way in 1954, and there are several theories of this kind.

[^sellars]: *Read through* von Fintel, page 271, note 5, who quotes him: "Russell's analysis is correct, but needs to be supplemented by an account of the conventions relating to the dynamics of discussion or argument, the order in which assertions should be made and challenged."

And people are not all alike. The authors single out [four participants][^four] who answered for the most part as Russell would, with the wide reading of "not". Another group of seven used CAN'T SAY for at least three of the eight sentences of the first kind, but not for those that tested whether they knew. The authors see them as the group closest to what theories of gaps predict, though of the answers of these seven to the first kind, half were FALSE. They give no such profile for the rest.

[^four]: *Read.* Footnote 13 of the article. The four pressed TRUE for 84.4 percent of the sentences of the kind "isn't bald", and FALSE for 96.88 percent of the kind "is bald". That this is how Russell would answer is our comparison. The authors say that the group of seven is too small for statistics.

## Is there a fact of the matter?

:::pause
Suppose that the experiment were repeated with a million people, and the numbers came out the same. Would we then know whether the sentence is false or has no truth value?
+++
We would know better what people press. Whether this is evidence about truth values is itself disputed, and not only between the two sides. More people do not change that. Those who dispute it will ask for evidence of another kind.
:::

There are different views about this too.

- [Scott Soames][^soames] wrote in 1976 that we can reliably tell what is true from what is not true, but that he does not think we can feel the difference between the false and what has no truth value. For him a gap is part of a theory, to be judged by what it explains.
- [Stephen Neale][^neale] holds that the matter can be decided for Russell. For him "My mother is dating the present king of France" is clearly false, and with it other sentences of this kind. On the simple account with gaps, as we described it above, they should be neither, just as the one about the bald king. Strawson himself was more careful, as we saw. Others have answered that small changes to such an example change our judgment.
- [Von Fintel][^diagnostic] works with gaps, and accepts that such sentences sound false. He denies that this alone tells us whether a sentence presupposes a king: our judgments "cannot serve as a direct diagnostic". Better evidence would be how such conditions behave when a sentence becomes part of a longer one. "If France has a king, the king of France is bald" does not seem to require a king. "Ann does not know that the king of France is bald" does seem to, though the king appears only in a part of it.

[^soames]: *Read through* von Fintel, page 274, who quotes Soames (1976).

[^neale]: *Read through* the article "Descriptions" in the *Stanford Encyclopedia of Philosophy*, [section 5.1](https://plato.stanford.edu/entries/descriptions/#ChaRusTruCon), which reports Neale's book *Descriptions* (1990). The article names Lasersohn, von Fintel, Yablo and Schoubye for the answer.

[^diagnostic]: *Read.* Page 295. "The right theory of presupposition will most likely be the one that best explains patterns of presupposition projection". *Projection* is the technical word for this behaviour. The two examples are ours.

[Florian Schwarz][^slow] brought in evidence of another kind: the time that people need. They took longer to call a sentence with "the" false, when the thing does not exist, than to reject a sentence that said outright that there is such a thing. He argues that this speaks for a presupposition that belongs to the meaning of "the". How much times can show about meanings is a question again. We have not looked for an answer from Russell's side.

[^slow]: *Abstract only.* "False but Slow: Evaluating Statements with Non-referring Definites", *Journal of Semantics*, [here](https://doi.org/10.1093/jos/ffu019). The article is not open, so we cannot say how large the difference was.

We leave it here. What one can take along is where the positions part. The theorem says what goes with what. The numbers say what people do. Between them lies the question what our judgments are judgments *of*: of truth and falsity, or only of what we are ready to accept.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sentence presupposes what both it and its denial need in order to be true.
- If both really need it, and it can fail, then the sentence has a gap, or the "denial" was not the denial.
- Before you look at data, write down what each theory predicts in its simplest form.
- A theory meets data together with assumptions about what people do. Say which of them you give up.
- Percentages of answers are not percentages of people.
:::

## Problems

:::write people proof | Answers and people
Suppose that thirty-three people each judge eight sentences of the kind "The king of France is bald", and that 50 of all these answers are CAN'T SAY. That would be about 19 percent, close to the 19.1 of the table. The numbers are invented: the article does not give them.

1. How many answers were there in all?
2. What is the smallest number of people who can have given those 50 answers, and what is the largest?
3. Somebody writes: "About a fifth of the people think that the sentence has no truth value." Name two things that are wrong with this.
+++ hint
Nobody can give more than eight of the 50 answers. For the largest number, think of how few each person can give.
+++
1. $33 \cdot 8 = 264$ answers.

2. Six people can give at most $48$ such answers, and seven can give $50$. So at least $7$ people did. At most it can be all $33$: let each of them give one, and seventeen of them one more, since $33 + 17 = 50$.

3. First, a fifth of the *answers* need not come from a fifth of the *people*. By the second part it could be seven people or all of them. Secondly, pressing CAN'T SAY is not the same as thinking that a sentence has no truth value. In the instructions of the experiment it was the button for the case that "you cannot decide".
:::

:::write if-there-is proof | If there is one
*If France has a king, then the king of France is bald.* This does not seem to require that France has a king. Let $\Omega$ be a set of situations, $A$ a sentence without a gap, "France has a king", and $P$ the set of situations in which it is true. Let $B$ be a sentence that presupposes $P$, "the king of France is bald". For "if $A$, then $B$" there are two proposals.

- *Infectious.* If $A$ or $B$ is neither, the whole is neither. Otherwise it has the usual value, which is $0$ only if $A$ has the value $1$ and $B$ the value $0$.
- *From left to right.* If $A$ is false, the whole is true, whatever $B$ is. If $A$ is true, the whole has the value of $B$. If $A$ is neither, the whole is neither.

1. What do the two proposals say about our own situation, in which $A$ is false and $B$ is neither?
2. Let $B$ have a gap only outside $P$. Show that with the second proposal the whole sentence never has a gap.
3. With the second proposal, does "if $B$, then $A$" have a gap in our situation?
+++ hint
For the second part look at the situations in $P$ and at those outside separately.
+++
1. With the infectious rule the sentence is neither true nor false. Reading from left to right, it is true.

2. Outside $P$ the sentence $A$ is false, so the whole is true. In $P$ the sentence $A$ is true, and the whole has the value of $B$. This is $1$ or $0$, since $B$ has a gap only outside $P$. So the whole has a value in every situation.

3. Yes. In our situation the first part $B$ is neither, so the whole is neither.

So the order of the two parts matters with this proposal. That agrees with the ear: "if the king of France is bald, then France has a king" sounds as if France were taken to have a king from the start. A theory of presupposition has to say which rule we follow, for each such word, and why. That is what is meant by explaining how presuppositions project.
:::
