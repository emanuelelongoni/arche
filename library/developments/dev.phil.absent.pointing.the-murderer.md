---
id: dev.phil.absent.pointing.the-murderer
title: Can the wrong words point at the right person?
status: draft
commission: the reading "wrong-words" of the inquiry "absent" in docs/proposals/levels (tree philosophy), a first sample outside mathematics; see docs/proposals/philosophy/README.md
checks: dev.phil.absent.pointing.the-murderer/checks/
mathematics: dev.phil.absent.pointing.the-murderer/mathematics.yaml
assumes: []
---

Smith has been murdered, and Jones is on trial for it. Jones shouts at the judge, laughs without a reason and talks to an empty chair. In the public gallery you turn to your neighbour and say:

> *The murderer of Smith is insane.*

Your neighbour looks at Jones and nods. A week later it comes out that Jones never touched Smith. Somebody else did it, and that person is perfectly sane.

:::write about line
Was what you said in the gallery true? Whom was it about?
:::

[The story is Keith Donnellan's][^donnellan], from 1966. This time nobody is missing. There *is* a murderer of Smith, and there is somebody you were talking about. They are not the same person.

[^donnellan]: *Read through* the article "Descriptions" in the *Stanford Encyclopedia of Philosophy*, [section 5.2](https://plato.stanford.edu/entries/descriptions/). Donnellan's article "Reference and Definite Descriptions" was not found open. How exactly Jones behaves is our addition, and so is the week.

## Two ways to use the same words

Donnellan sets another scene beside it. A detective stands before Smith's body, and it is a terrible sight. Nobody is suspected yet. The detective says the same words: "The murderer of Smith is insane."

:::pause
What does the detective want to say, and what did you want to say in the gallery? For each of you, who would have to be insane for you to be right?
+++
The detective means: whoever did this is insane. They are right if there is one murderer and that person is insane, whoever it may be.

You meant Jones. You were right about what you wanted to say if Jones is insane, whether or not Jones did it. "The murderer of Smith" was a way to make your neighbour look at the right person. "The man over there" would have done as well.
:::

Donnellan calls the first use *attributive* and the second [*referential*][^uses]. In the second use, he says, the description is

> "merely a device for getting one's audience to pick out or think of the thing to be spoken about, a device which may serve its function even if the description is incorrect."

[^uses]: *Read through* Kent Bach, "Referentially Used Descriptions: A Reply to Devitt", *European Journal of Analytic Philosophy* 3 (2007), 33–51, [open here](https://hrcak.srce.hr/93210), page 36, which quotes page 304 of Donnellan's article.

## How far apart are they?

We can compare the two without knowing yet what the words mean. Take a set $M$ of people. Let $F$ be the property of having murdered Smith, and let $a$ be Jones. For every property $G$, for instance that of being insane, there are two sentences: one about whoever fits the words, and one about Jones.

:::atom logic.descriptions.pointing | Describing and pointing
Let $F$ be a property of the elements of a set $M$ and let $a \in M$. For a property $G$ let $S_G$ be the sentence "exactly one element is $F$, and it is $G$", and compare it with $G(a)$, "$a$ is $G$".

(a) If $a$ is the only element that is $F$, then $S_G$ and $G(a)$ have the same truth value for every $G$.

(b) If $a$ is not the only element that is $F$, or is not $F$ at all, then there is a $G$ for which $G(a)$ is true and $S_G$ is false.

(c) If exactly one element is $F$ and it is not $a$, then all four combinations of truth values of $S_G$ and $G(a)$ occur, each for some $G$.
:::

*Proof.* (a) If $a$ is the only one that is $F$, then $S_G$ says that $a$ is $G$.

(b) Let $G$ be the property of being $a$. Then $G(a)$ is true. If $S_G$ were true, exactly one element would be $F$, and it would be $a$. This was excluded.

(c) Let $b$ be the only element that is $F$, and $b \ne a$. By (a), used for $b$, the sentence $S_G$ says that $b$ is $G$. So we need a property for each way to give truth values to the two different elements $b$ and $a$. These four will do: a property that every element has, being $b$, being $a$, and a property that no element has. $\blacksquare$

$S_G$ is what Bertrand Russell took ["the $F$ is $G$"](/read/dev.phil.absent.denial.two-ways-not-bald) to mean. [In the murder case][^four] we are in part (c), and from the truth or falsity of one sentence alone nothing follows about the other.

[^four]: ![four]
  The shaded area is $F$: only $b$ did it, and $a$ is Jones. The line encloses those who are $G$, here insane. First the upper row, then the lower one, each from left to right: both sentences are true, only the one about whoever did it, only the one about Jones, neither.

If Jones *is* the murderer, we are in part (a), and the two sentences are never apart. As long as the words fit one person alone, and this is the one you mean, no sentence of this form can show which of the two you have said. So whoever wants to tell the two apart by the truth of such sentences needs cases in which the words do not fit exactly the one who is meant.

::drills apart

## Said and meant

So is it part of the meaning of the words that they can be used to point? Donnellan himself is not clear about it. Saul Kripke answered [in 1977][^kripke]: nothing in Donnellan's scenes forces us to say so. What the words of a sentence say is one thing, and what somebody wants to get across with them is another.

Those who answer in this way point to other cases. [Paul Grice][^grice] imagines a letter that recommends a student. It says only that the student is punctual and has excellent handwriting. The reader understands that the student is weak. Yet nobody would look up "excellent handwriting" in a dictionary and add a new meaning.

[^kripke]: *Read through* the same section of the *Encyclopedia*, 5.2, which reports Kripke's article "Speaker's Reference and Semantic Reference" (1977). The article says also that Kripke took another difficulty more seriously. It is the one with the table, further down, and the article speaks of it in [section 5.3](https://plato.stanford.edu/entries/descriptions/#ArgInc). That Donnellan is not clear about it is said in section 5.2 and by Bach, page 35.

[^grice]: *Read through* the same section. That a dictionary would not be changed is our way to say it.

One of Kripke's examples, [as it is told there][^leaves], has a name in it. You see somebody far away raking leaves, you take them for Jones, and you say: "Jones is really working up a sweat today." It is Johnson. On this view you have said something about Jones, and what you wanted to tell was something about Johnson. But nobody, says Kripke's argument, would conclude that the name "Jones" has two meanings and now and then stands for Johnson. So why should "the"?

[^leaves]: *Read through* the same section. We have not seen the example in Kripke's own words.

In this account the sentence in the gallery has one meaning, Russell's, and besides that there is what you meant by it.

:::pause
Try it out. The first case is that of the gallery. Suppose that Jones is innocent and really insane, and that the true murderer is sane. In the second case Jones is innocent and *sane*, and the true murderer is insane. In each case, is what you *said* true? Is what you *meant* true?
+++
In the first case, what was said is false, because the one murderer is sane. What was meant is true, because Jones is insane.

In the second case it is the other way round. What was said is true, by luck. What was meant is false.

Those who defend this account count it [in its favour][^hesitate]. We hesitate when somebody asks whether such a sentence was true, and the account says why: two things are there to be judged, and they differ.
:::

[^hesitate]: *Read through* the same section. The second case is due to Jennifer Hornsby (1977). Stephen Neale used it for this argument in his book *Descriptions* (1990). Later he gave the difference between saying and meaning a smaller part in this question, and he still held that Russell's analysis is right in its basic features (reported by Devitt, page 8).

[There is a remainder][^residue]. Suppose that the detective is wrong about something else: a whole gang killed Smith, and every one of them is insane. "The murderer of Smith is insane": is this true? For Russell it is false, since there is not exactly one murderer. Again we hesitate. But here the detective means nobody in particular, so the explanation just given does not help.

[^residue]: *Read through* the same section, which takes the case from Peter Ludlow and Gabriel Segal (2004).

## But we do it all the time

Michael Devitt does not accept this. A letter about handwriting is a rare trick, and one has to think for a moment to understand it. "The" is not like that. You say "the table is covered with books", and "the dog wants to go out", and in most cases you mean a certain table and a certain dog. If Russell's sentence is about the whole world, it is false, since there are many tables. And nobody notices.

[Devitt][^devitt] concludes that pointing belongs to the meaning. The basis of his view, he writes,

> "is not simply that we *can* use a definite referentially, it is that we *regularly* do so."

[^devitt]: *Read.* Devitt, "Referential Descriptions and Conversational Implicatures", *European Journal of Analytic Philosophy* 3 (2007), 7–32, [open here](https://hrcak.srce.hr/93209), page 10, where he quotes an article of his own from 2004. *Definite* is short for a phrase with "the".

If people regularly use an expression to do something, he argues, and no special setting is needed for it, this is strong evidence for a convention, and conventions make meanings. So "the" has two meanings. One is Russell's. The other is close to that of "that" in "that table": it holds on to a thing that the speaker sees, or has seen, or has heard of.

And he has an argument against the other side. If you say one thing in order to convey another, there must be [something that you say][^say]. What is it in the case of the table? Not that there is one table in the whole world. That it is the only table in this room, or the only one you bought last year? Often a speaker could not tell which, and still we understand at once.

[^say]: *Read.* Devitt, pages 18 and 19. The table is his example, and what might be added to it is ours. An account that adds such words, and one that speaks only of the things around us, have been given in Russell's defence. Devitt argues that neither works, when somebody points, for a speaker who knows too little about the thing, or has false beliefs about it.

[Kent Bach][^bach] agrees with more of this than one would expect. Most uses of such phrases are of this kind, he writes. They are regular. They cannot be explained as Grice explains the letter. But from all this it does not follow that there is a second meaning. A use can become standard while the words keep the one meaning they have, and it is this meaning that serves us when we point. "The" signals that there is one thing to be found, and the hearer looks for the one that the speaker must have in mind.

So [the argument about the table][^between] does not touch him, he says. He does not claim that we point *by* saying something about the only table. Devitt finds that something is missing here: Bach has not shown what the one meaning contributes when somebody points.

[^between]: *Read.* Bach, pages 37 to 40, and Devitt, pages 23 and 24. Devitt speaks there of an earlier article by Bach, and Bach's answer is the reply to it.

[^bach]: *Read.* Bach, pages 34, 36 to 38 and 45 to 47. Devitt and Bach had discussed the matter before, and these two articles stand in the same issue.

Bach gives several reasons against a second meaning. Here are three.

- If "the" had two meanings, there should be languages with two articles, one for each use. Bach knows of none, and of many with one article only.
- "Caesar's wife" can also be used in both ways, and there is no "the" in it that could have two meanings.
- With two meanings, somebody could have learnt only one of them. This person would understand "the man over there is drunk" and be lost at "the next Pope will probably be Italian". It is hard to believe that there could be such a person.

:::pause
Somebody might argue: we can work out the pointing use from the one meaning, so no second meaning is needed. Devitt has an answer to this. The verb *to incense*, he says, means to make something fragrant with incense. Then people used it as a picture, for making somebody very angry. We can still work out how one gets from the first to the second. Is the second therefore only a use, and not a meaning?
+++
No. Today "to incense somebody" *means* to make them very angry, whether one sees the picture or not. That we *can* explain a use by an older meaning does not show that it has not become a meaning itself.

So an explanation of how pointing with "the" might have come about does not settle the question for Bach's side. Bach grants this. His account, he says, does not depend on which use came first. And it does not show that Devitt is right, since the regular use is there in both accounts.
:::

[A picture][^incense] that has become a meaning is called a *dead metaphor*. Much of our language is made of them, says Devitt.

[^incense]: *Read.* Devitt, pages 13 and 14, who takes the example from Marga Reimer (1998).

::drills evidence

## Where could an answer come from?

:::pause
Devitt and Bach agree on the facts about use, or nearly. Say briefly what they disagree about, in such a way that both would accept your words.
+++
Our attempt: *"The" is regularly used in two ways. Is this best explained by two meanings, or by one meaning that is at work in both uses?*

This is a question about "the", but not only about "the". Behind it is another: what is a meaning, and by which signs does one recognise it?
:::

Two kinds of evidence have been brought in from outside. Neither has ended the discussion.

**Other languages.** There *are* languages with two words for "the". In [Fering][^fering], which is spoken on a North Frisian island, one says *a kuupmaan*, "the grocer", for the only one there is, and nothing more is needed to know who it is. If somebody has bought a horse, and one goes on to speak about this horse, one says *di hingst*, "the horse". The other article would be wrong in each of the two sentences. In German there is a trace of this, in the difference between *zum Haus* and *zu dem Haus*, which are both "to the house". The short form goes with the grocer, the long one with the horse.

[^fering]: *Read.* Florian Schwarz, "Weak vs. strong definite articles: Meaning and form across languages" (2019), [open here](https://doi.org/10.5281/zenodo.3252012), pages 6 to 9. The Fering sentences are from the work of Karen Ebert (1971). That Fering is spoken on an island is not in this article.

:::pause
Is this the language that Bach was asking for?
+++
Not as it stands. In Schwarz's account the first article says that there is only one, and the second takes up something that was mentioned before. That is not the difference between "whoever fits" and "the one I have in mind". You can surely have a certain grocer in mind, and use the first article. (This last remark is ours.)

But it does show that what we put into one word can be two things elsewhere. So one can ask for each such language which uses go with which article. What Bach says about languages can be examined, and need not be left to what we can imagine.
:::

**Experiments.** [Wojciech Rostworowski and Natalia Pietrulewicz][^experiment] asked ordinary speakers about sentences in which the words do not fit the person. They report that the answers agree with Donnellan's side: such a sentence can be about somebody who does not have the property. They find the explanation by "said" and "meant" unconvincing, and propose a third account. In it "the $F$" does stand for something that is $F$, namely the one that stands out most in the situation. How this goes together with the answers the abstract does not explain.

[^experiment]: *Abstract only.* "Are Descriptions Really Descriptive? An Experimental Study on Misdescription and Reference", *Review of Philosophy and Psychology* 10 (2019), 609–630, [here](https://doi.org/10.1007/s13164-018-0418-z). We could not open the article itself, so we cannot say how many people were asked, or what.

What people answer and what a sentence means need not be the same thing, though. We have met this before, with [thirty-three people and the king of France](/read/dev.phil.absent.gap.thirty-three-people).

## Back to the king

It is carnival. In a corner of the ballroom stands a man in a golden crown and a blue cloak with lilies. His hair is gone. Somebody whispers: "The king of France is bald." Take the words literally, and not as the name of a costume.

:::write carnival proof
Now you know four ways to answer the question whether this is true. Say for each what it would answer, in this situation, and what it has to pay for it.

1. Russell's, with three claims.
2. That of Frege and Strawson, with a gap.
3. The one with a stand-in.
4. The one in which "the" can point.
+++ hint
Only the fourth is about the man in the corner because he is meant. The first two leave him out when they say what is true. For the third it matters only what was agreed on. But some of them can say something about him in another way.
+++
1. *False*, since France has no king. That we understood something true has to be explained in another way: it was meant and not said. The price is that what we say and what we mean come apart very often.

2. *Neither true nor false*, since there is no king whom the words could be about. "Neither" is a value of its own, and one has to say what it does in longer sentences. That we understood something true has to be explained here as well.

3. *That depends on the agreement.* If the crown stands in, the answer is "true" if it is enough to have no hair, and "false" if only people can be bald. If somebody had agreed on the man in the corner, it would be about him. Every sentence has a value, and where the words do not fit, this value tells us nothing about any king. It was made for calculating, and not as an account of what people whisper.

4. *True, if one can point with words that do not fit*, as Donnellan's scenes suggest. Then the sentence is about the man in the corner, and he is bald. But this is disputed even among those who think that pointing belongs to the meaning. If the word after "the" is a part of what is said, for instance "that one is king of France, and he is bald", the sentence is false. The price is that "the" has two meanings, and one has to say when which of them is in play.
:::

[We have asked four times][^last] what a sentence says when its words fit nothing, or not the one who is meant. No answer came out that everybody accepts. But it is not true that nothing came out. For each answer we can now say what it keeps, what it gives up, and which observations are hard for it. That much can be known, and some of it can be proved.

[^last]: *Read.* Devitt, pages 30 and 31, holds that the word after "the" counts. He names three ways in which it may, among them "That is F and G", and does not choose between them in this article. Bach, page 45: "Can 'the F' refer to something that is not F?"

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "The $F$ is $G$" can be about whoever fits the words, or about somebody whom the speaker means.
- If the words fit exactly the one who is meant, the two never differ in truth value. They can differ if the words do not fit the one who is meant, or fit somebody else as well.
- Ask of a surprising use: is it said, or only meant?
- That a use is regular is evidence for a meaning of its own. Whether it is enough is disputed.
- State a disagreement in such a way that both sides would accept your words.
:::

## Problems

:::write how-many proof | When the words fit nobody, or several
Part (c) needs exactly one element that is $F$, and it is not $a$. Then all four combinations of truth values of $S_G$ and $G(a)$ occur. Now let $M$ have at least two elements.

1. Suppose that no element is $F$. Which combinations occur?
2. Suppose that several elements are $F$. Which occur?
3. Which occur if $a$ is the only element that is $F$?
4. Conclude: $S_G$ can be true while $G(a)$ is false, for some $G$, only in one of the four kinds of situations. Which one is it, and in which of the two cases of Jones and the murderer is $S_G$ true and $G(a)$ false?
+++ hint
What does $S_G$ need, before $G$ comes in at all?
+++
1. $S_G$ is false for every $G$. $G(a)$ can be true or false, for instance if $G$ is being $a$, or a property that nothing has. So two combinations occur.

2. $S_G$ is false again for every $G$, since it says that exactly one element is $F$. The same two combinations occur.

3. By (a) the truth values are equal. Both are true if $G$ is being $a$, and both are false if no element is $G$. So again there are two. Both false is still possible, and both true takes the place of the case in which only $G(a)$ is true.

4. Only if exactly one element is $F$ and it is not $a$. This is the case in which Jones is innocent and sane, and the true murderer is insane. Something true is said, and something false is meant.
:::

:::write everyone proof | Everyone
Here Jones and Smith are other people, both alive and well. Jones gives a seminar, and everybody knows that Smith is the only one who takes it. Jones throws a party, and nobody comes but Smith. The next morning somebody asks Jones how it was. "Well," says Jones, "everyone taking my seminar turned up."

1. What does Jones say, and what might Jones be hinting at?
2. Stephen Neale gives this example. Nobody, he says, would conclude that "every" has a second meaning with which it points at Smith. How does an argument about "the" come from this?
3. What would Devitt answer? Do you find the answer convincing? Give your reason, and one observation that would make you change your mind.
+++ hint
For the third part ask how often we use "everyone" to speak of a certain person.
+++
1. Jones *says* that all who take the seminar came, and this is true. On the reading that the story intends, Jones hints that nobody came but Smith. The words leave open whether there were other guests.

2. The argument goes like this. In both cases a phrase is used to speak of a certain person, whom everybody can identify. For "every" we explain this without a second meaning, by what is reasonable in a conversation. If this explains the use of "the" as well, a second meaning is superfluous there too.

3. Devitt grants the explanation for "every". But such a use of "every" is rare, and it needs a special setting: everybody has to know that Smith is alone in the seminar. "The" is used in this way every day, and no such setting is needed. So for him the two cases differ in just what matters.

   To the last question there is no single right answer. One good reason *for* him: what is learnt and used as a habit need not be worked out afresh each time. One good reason *against* him: a habit can be a habit of using *one* meaning. What might change your mind is, for instance, a language in which the two uses need different words, or a language without such a word in which people do just the same with other means.
:::

