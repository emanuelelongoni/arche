---
id: dev.ling.quantity.learned.gleeb
title: Is there a reason why no language has such a word?
status: draft
commission: the reading "learned" of the inquiry "quantity" in docs/proposals/levels (tree language), a first sample in linguistics; see docs/proposals/linguistics/README.md
checks: dev.ling.quantity.learned.gleeb/checks/
mathematics: dev.ling.quantity.learned.gleeb/mathematics.yaml
assumes: []
---

Here is a new word: *gleeb*. Nobody will tell you what it means. You see a picture and a sentence, you say whether the sentence is true, and you are told whether you were right. After sixteen pictures you are on your own.

::live gleeb

:::write guess line
What does "gleeb" mean, do you think? If you do not know, say what you tried.
:::

:::pause
What was the word? Open this only when you have finished.
+++
There were two words, and you were given one of them by chance. Either "gleeb of the circles are red" meant that *not all* of the circles are red, or it meant that *not only* circles are red. You can ask for the other one and try again, though now you know too much. (There was always a red circle in the pictures, so "some but not all" fits as well as "not all".)
:::

Tasks much like this one have been given to English-speaking and to Dutch children, and to several hundred adults. The question behind it was large. There is a claim that a word like "every" can have only certain meanings, in every language of the world. Half of those who try the task are given a word that the claim forbids. Can it be that people are unable to learn it?

## Two words that look alike

The two meanings are "not all" and "not only". They were [chosen with care][^chosen]. Each is the denial of something simple. Neither is a single word in English. And they are mirror images: "not all $A$ are $B$" says that something is in $A$ and not in $B$, and "not only $A$ are $B$" that something is in $B$ and not in $A$.

[^chosen]: *Read.* (That is, we have opened the source itself. *Read through* means that somebody else reports it.) Jennifer Spenader and Jill de Villiers, "Are conservative quantifiers easier to learn?" (2019), [open here](https://slpl.science.uva.nl/AC/AC2019/uploaded_files/inlineitem/Spenader_and_de_Villiers_Are_conservative_quantifie.pdf). They write that neither meaning exists as a single word in English or Dutch, "or any other language, as far as we know". The pair was chosen by Tim Hunter and Jeffrey Lidz.

The difference is where one has to look. For the first the circles are enough. For the second one must look at the squares. So the first is [conservative][^conservative] and the second is not.

[^conservative]: A relation $Q$ between sets is *conservative* if $Q(A, B)$ always has the same value as $Q(A, A \cap B)$. "Every fish swims" and "every fish is a fish that swims" say the same, "only fish swim" and "only fish are fish that swim" do not. See [What does "every" say about two sets?](/read/dev.ling.quantity.every.who-swims) The claim is the subject of [How many words like "every" could there be?](/read/dev.ling.quantity.counted.sixty-five-thousand)

:::pause
Suppose that conservative words are much easier to learn. How could this explain that languages have no others?
+++
Every language has to pass through children who learn it. A word that is hard to learn is often learned wrongly, or not at all, and after some generations it is gone or means something else. So what is hard to learn becomes rare. This needs no plan and no rule: it is enough that learning goes wrong a little more often. To explain that there is *no* such word, and not only few, the difficulty would have to be great.

It can be tested, because it makes a prediction about people who learn a word today.
:::

## Four studies that do not agree

**2013.** [Tim Hunter and Jeffrey Lidz][^hunter] showed twenty children of about five cards with boys and girls, some on a beach and some on the grass beside it. A picky puppet likes a card "because gleeb girls are on the beach". After five cards the children sorted five new ones themselves. Those who were taught *not all* sorted 4.1 of the 5 correctly on average, and half of them made no mistake. Those who were taught *not only* sorted 3.1, and one child was perfect.

[^hunter]: *Read through* the articles of 2019 and 2022, which describe the experiment. "Conservativity and learnability of determiners", *Journal of Semantics* 30 (2013), is not open. The number of children is from the article of 2022, and the averages are from that of 2019.

**2019.** [Jennifer Spenader and Jill de Villiers][^spenader] did the same with eighteen adults, then with children, then in another way with Dutch children, whose puppet moved things around until the sentence was true. Every difference that they found was small enough to be chance. Four adults did *not only* perfectly. Those who did said that they had looked for boys on the beach. For this, the authors remark, one does not need the sentence at all. Some also said that "gleeb" meant "non-".

[^spenader]: *Read.* The same article as before. Its third experiment taught Dutch children a new word for *all* and one for *only*, and most of them got all ten test items right. In the fourth, with *not all* and *not only*, few learned anything: five of 18 children and four of 19.

**2022.** [Tyler Knowlton, John Trueswell and Anna Papafragou][^knowlton] changed the words and the sentence. The words were "all but one of the circles are blue" and "the circles outnumber the blue things by one", so that there was no "not" in them. The sentence was "gleeb *of the* circles are blue". Sixty adults took part in each of three experiments. In the third the meaning was even explained to them in words. And in each only those with the conservative word were better than chance. The authors take this for evidence that a word like "every" cannot be learned with such a meaning.

[^knowlton]: *Read.* "New evidence for the unlearnability of non-conservative quantifiers", [open here](https://platform.openjournals.nl/PAC/article/download/21748/23450/53448), pages 367 to 372. The averages are shown only in a drawing.

**2026.** [Sonia Ramotowska, Leendert van Maanen and Jakub Szymanik][^ramotowska] went back to *not all* and *not only*, with "of the", many more pictures and many more people. The 44 with *not all* gave 66.6 percent correct answers in the test, and the 46 with *not only* gave 52.5.

[^ramotowska]: *Read.* "Adult learning of a novel quantifier tracks semantic universals", *Cognition* 273 (2026), article 106523, [open here](https://doi.org/10.1016/j.cognition.2026.106523). There were 84 pictures for learning and 12 for the test. The article also tests other properties of such words, with further groups of people.

[The picture][^results] shows the averages next to each other, except those of 2022, which the article does not give as numbers. The line at one half is what one reaches by guessing.

| | Taught to | "of the"? | Better with the conservative word? |
|:--|:--|:--|:--|
| 2013 | children | no | yes |
| 2019 | adults, children | no | not shown |
| 2022 | adults | yes | yes |
| 2026 | adults | yes | yes |

[^results]: ![results]
  *Counted.* Percent of correct answers in the test. Dark: *not all*. Light: *not only*. From above: children 2013, adults 2019, children 2019, Dutch children 2019, adults 2026.

::drills looking

## Better than chance

In the last study somebody counted as having learned the word if at least [ten of the twelve][^threshold] test answers were right. Why ten? Whoever guesses is right half of the time, and gets six on average. But with some luck one can get more.

[^threshold]: *Read.* Ramotowska, van Maanen and Szymanik give the threshold and the probability, 0.019, without the calculation, which is ours.

There are $2^{12} = 4096$ ways in which twelve answers can be right or wrong, and for a guesser all are equally likely. All twelve are right in one of them, eleven in 12, and ten in 66. Together this is 79 of 4096, or about 1.9 percent. So one guesser in about fifty passes.

By this measure 43 percent of the 44 people with *not all* learned it, so nineteen. Of the 46 people with *not only* it was two.

:::pause
The authors conclude from these two people that the word can be learned "to some extent". Suppose that all 46 had only been guessing. How many would you expect to pass?
+++
About $46 \cdot \frac{79}{4096}$, which is 0.89, so nearly one. That there are two or more is no great surprise then: the probability is about 22 percent. So the two *may* have learned the word, and two lucky guessers would look just the same. The number alone does not tell.

With *not all* there is no such doubt. Among forty-four guessers one would expect fewer than one to pass, and nineteen is practically impossible.
:::

There is a trap on the other side as well. That *no difference was found* does not mean that *there is no difference*. In the experiments with the beach only about ten people were taught each word. With so few a difference has to be very large to stand out from chance. [The authors of 2026 say so][^power] about both studies, the one that found a difference and the one that did not.

[^power]: *Read.* From the introduction of their article: both experiments "were highly underpowered". Spenader and de Villiers admit themselves that there may have been too few pictures for learning.

::drills chance

## It depends on the sentence

Let us suppose that the difference of 2022 and 2026 is real. What exactly is hard about the word that is not conservative?

Two observations seem to point away from its meaning.

**As a verb both were learned.** Knowlton and the others had a fourth experiment, with the same pictures and 59 people. One group heard "the circles gleeb the blue circles", and the other "the circles gleeb the blue shapes". Here "gleeb" is a verb, as in "the circles outnumber the blue shapes by one". Both groups did better than chance, and no difference between them was found. So people can learn to compare the circles with all blue things. That it is just as easy is not shown by this.

**"Of the" may make it harder.** [An earlier experiment by Ramotowska][^without] was much like the one of 2026, but without "of the". It found no difference. But these are two studies with different people, and nobody has compared both sentences in one, as far as we know. In English one can say "all of the circles" and "most of the circles", and one cannot say "only of the circles". Whoever hears "gleeb of the circles" will hardly think of a word like "only".

[^without]: *Read through* the article of 2026, which compares the two in its discussion. Ramotowska's earlier work is from 2022.

:::pause
So what did the experiments with "of the" test: whether a meaning can be learned, or whether it can be learned *as the meaning of a word like "every"*?
+++
The second. For the claim about languages this is the right question, since the claim is about such words. But the explanation then changes. If the meaning itself can be learned well enough elsewhere, the reason why languages have no such word does not lie in what people can think or tell apart. It lies in what this place in a sentence allows.
:::

## Four explanations

Here are four of the explanations that are discussed. (One more, that the human language faculty has only conservative building blocks, is in [How many words like "every" could there be?](/read/dev.ling.quantity.counted.sixty-five-thousand))

**Learning.** [Such words are harder to learn, and so they get lost][^learning]. The authors of 2026 see support for this in their results. They add that the reason may lie in the grammar, and that the copying view "might be on the right track". Spenader and de Villiers had concluded from their results that easier learning is "not a plausible explanation".

[^learning]: *Read.* The abstract of the article of 2026 speaks of "evidence for the learnability hypothesis", for all three properties that were tested. For this one, the discussion says that one could also see the cause in "imposed grammatical constraints".

**Copying.** When we understand "gleeb fish swim", the grammar puts "fish" into the second part as well, as if we heard "gleeb fish are fish that swim". [Jacopo Romoli][^romoli] has worked out, in a changed form, an idea that goes back to Gennaro Chierchia and Danny Fox. What the copy does can be calculated.

[^romoli]: *Read.* "Toward a structural account of conservativity", [open here](https://ojs.ub.uni-konstanz.de/sub/index.php/sub/article/download/478/411/). Our way of putting it leaves out how the copy comes about. The first page explains the idea, and pages 380 to 385 the difficulties. A related proposal is by Amir Anvari, "Copies, presuppositions and conservativity" (2026), [open here](https://amiraanvari.github.io/docs/anv-cons06.pdf).

:::atom logic.quantifiers.copied | Say the noun twice
For a relation $Q$ between two sets let $Q^c$ be the relation with

$$Q^c(A, B) \quad\text{if and only if}\quad Q(A, A \cap B).$$

Then $Q^c$ is conservative, and it is equal to $Q$ if and only if $Q$ is conservative.
:::

On this view a word may be given any meaning, and we would still [only ever hear a conservative one][^copies]. "Not only" would become "not only fish are fish that swim", which is never true, and such a word is of no use. "Outnumber by one" would become "the fish outnumber the fish that swim by one", and this is "all but one". So the people of 2022 could not learn the second word, since what they were taught was not what the sentence would let them hear.

The view has a price. In our sentences the noun belongs to the subject, and it is usually assumed that a subject can be understood where it stands, without a copy. Then the odd meaning would come to light. Romoli considers two ways out: that such phrases always move and leave a copy, or only that they always could. The second is not enough for a word such as "outnumber by one", which still says something after the copying. So it seems to Romoli that one would have to assume that they always move, and this still needs [a justification of its own][^move]. And Spenader and de Villiers find it surprising, on such a view, that children learned a word for *only* so easily.

[^copies]: ![copies]
  What the copy makes of some meanings, for finite sets. On the left what a word might mean, on the right what one would hear.

[^move]: *Read.* Pages 384 and 385. Romoli's examples there are other words, such as one that means "more than". That the same holds for "outnumber by one" is our conclusion.

**No second set at all.** Perhaps it is wrong that "every" compares two sets. ["Every" may rather call up *one* set][^restricted], the fish, and then say something about its members, one after the other: each of them swims. The swimmers are never gathered. Then no word of this kind could speak about all swimmers, whatever it meant. Knowlton, Trueswell and Papafragou take their results as support for views on which the property belongs to the core of what such words mean, and this is one of them.

[^restricted]: *Read through* Shane Steinert-Threlkeld and Jakub Szymanik (2026), page 34, [open here](https://arxiv.org/abs/2611.15804), and named in the article of 2022. The view is that of Knowlton, Paul Pietroski, Jeffrey Lidz and others, who support it with experiments on how people check such sentences.

**An accident.** Languages might have had such words, and it so happens that none does. [Knowlton, Trueswell and Papafragou][^accident] mention this as logically possible. They think it unlikely that needs of communication are the reason, since languages do have ways to say "only" and "identical to".

[^accident]: *Read.* Page 367. The words are "a historical accident".

These views do not all exclude one another. In a long survey of 2026 Shane Steinert-Threlkeld and Jakub Szymanik, who is also one of the authors of the last experiment, [draw a conclusion from all of it][^lexical]: the evidence suggests to them that this is not a law about the meanings of single words, but about how sentences are put together, or about what words like "every" do in them. That would fit the second and the third explanation. It is their reading of the evidence, and the authors of the other studies read it in other ways.

[^lexical]: *Read.* Pages 33 and 34: "it may not be a lexical property universal at all". They also report that neural networks learned both kinds of words equally well, and that this may be due to how the pictures were given to them.

:::recall guess

:::pause
Choose two of the four explanations. What would you have to observe to tell them apart?
+++
There are several good answers. One of them: *copying* says that a word taught as "the fish outnumber the swimmers by one" is heard as "all but one". So those who are taught it should make particular mistakes. They should say yes whenever exactly one fish does not swim, however many ducks do. If instead the word is only *hard to learn*, there is less reason to expect just these. The test would not be perfect: somebody who finds a word hard may also settle on the nearest easy meaning.

This test is our own suggestion. We do not know whether the data have been looked at in this way.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before you believe that a group did better than chance, calculate what chance does.
- "No difference was found" and "there is no difference" are two sentences. Ask how large a difference would have been noticed.
- Look at the exact sentence that people were given. A small change such as "of the" can decide the result.
- If something is hard in one place and easy in another, look for the reason in the place.
- An explanation is worth more if it says which mistakes people will make.
:::

## Problems

:::write one-word-more proof | What becomes of "more than"
Suppose that the copying view is right, and that a language has a word *blick*, so that "blick fish swim" means that there are more fish than swimmers. There are finitely many of both.

1. What would one hear, once "fish" has been put into the second part too? Show that this is "not all fish swim".
2. Languages seem to have no single word like "every" that means "not all". Is this a difficulty for the copying view?
+++ hint
$A \cap B$ is a part of $A$. When does it have fewer elements than $A$?
+++
1. One would hear that there are more fish than fish that swim, $|A| > |A \cap B|$. Since $A \cap B$ is contained in the finite set $A$, it has fewer elements exactly if some element of $A$ is missing in it. So the sentence says that some fish does not swim, which is "not all fish swim".

2. It is something that this view does not explain. "Not all" is conservative, so copying changes nothing about it, and a word with this meaning would be heard as it is meant. That there seems to be none needs another reason. The gap was pointed out by Laurence Horn, and it is a puzzle of its own. The example is Romoli's, whose article also leaves this gap to an explanation like Horn's. This does not refute the view: it was made to explain why there are no words of one kind, and does not claim to explain every gap.
:::

:::write eight-of-eight proof | How many pictures?
A test has $n$ pictures, and each is answered with yes or no.

1. What is the probability that a guesser gets all of them right? For which $n$ is this less than one in a hundred?
2. In the experiment of 2013 there were five test cards. Two words were taught to ten children each. Suppose that all twenty guess. How probable is it that at least one of them sorts all five correctly?
3. A child has sorted all five correctly. Does this show that it has learned the word? Distinguish two cases: the child was chosen beforehand, or it was picked out because of its result.
+++ hint
For the second question calculate first how probable it is that nobody does it.
+++
1. $\frac{1}{2^n}$. Since $2^6 = 64$ and $2^7 = 128$, it is less than one in a hundred from $n = 7$ on.

2. One child fails to get all five with probability $\frac{31}{32}$. All twenty fail with probability $\left(\frac{31}{32}\right)^{20}$, which is about $0.53$. So with a probability of about $0.47$ at least one has a perfect result.

3. If the child is picked out because of its result, this shows little: among twenty guessers there is such a child nearly half of the time. If it was chosen beforehand, it says more, since a guesser does this only once in 32 times. And if half of a group are perfect, as was reported for the children who were taught *not all*, guessing is no explanation any more.
:::
