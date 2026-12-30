---
id: dev.ling.quantity.exceptions.thirty-percent-locals
title: Are the exceptions exceptions?
status: draft
commission: the reading "exceptions" of the inquiry "quantity" in docs/proposals/levels (tree language), a first sample in linguistics; see docs/proposals/linguistics/README.md
checks: dev.ling.quantity.exceptions.thirty-percent-locals/checks/
mathematics: dev.ling.quantity.exceptions.thirty-percent-locals/mathematics.yaml
assumes: []
---

A company opens in a village with forty inhabitants. It hires twenty people, and six of them are from the village. A newspaper could write either of these:

> *The company hired 15 percent of the locals.*
>
> *The company hired 30 percent locals.*

[Both are true][^hired]. Six is 15 percent of forty, and 30 percent of twenty. The six people are the same, and so are the two sets, the locals and the people hired.

[^hired]: ![hired]
  Above, the forty locals. Below, the twenty who were hired. The dark part is the same six people.

:::write guess line
"Every fish swims" can be checked by looking at the fish alone. Which of the two sentences about the company can be checked by looking at the locals alone?
:::

This matters because there is a claim about all languages: that words like "every", which are put to a noun, always keep to the things that the noun names. In "every fish swims" the ducks do not count. Such words are called [conservative][^conservative]. If "30 percent" is a word of this kind in "30 percent locals", the claim is false.

[^conservative]: A word stands for a relation $Q$ that says yes or no to a pair of sets $(A, B)$, such as the fish and the swimmers. It is *conservative* if $Q(A, B)$ always has the same value as $Q(A, A \cap B)$: "every fish swims" and "every fish is a fish that swims". More on this in [What does "every" say about two sets?](/read/dev.ling.quantity.every.who-swims) Such words are often called *determiners*.

A single exception would be enough. Several have been proposed. We look at three of them, and at what can be said on each side.

## "Only"

*Only fish swim.* To check this one looks at the animals that are not fish. If we read the sentence in this way, "only" is not conservative. [Some have taken it for a determiner][^taken], and then the claim is false. [Kai von Fintel and Lisa Matthewson][^only] recall three reasons against this:

- "Only" goes with names, as in *only John slept*. One does not say "every John" of one particular John.
- "Only" can stand on top of another determiner, as in *only two books were bought*.
- "Only" can go with what is no noun at all: *John only bought jewelry*.

[^taken]: *Read.* Shane Steinert-Threlkeld and Jakub Szymanik say so in a survey of 2026, [open here](https://arxiv.org/abs/2611.15804), and Jacopo Romoli names De Mey (1996) for it. *Read* means that we have opened the source itself. *Read through* means that somebody else reports it.

[^only]: *Read.* "Universals in semantics", *The Linguistic Review* 25 (2008), page 163, [open here](http://web.mit.edu/fintel/fintel-matthewson-2008-universals.pdf). The three sentences are theirs. They call the arguments familiar, and take "only" for a word more like an adverb.

So "only" keeps other company than "every". The reasons are taken from grammar and do not mention what the word means, and this is what makes them worth something. If one said instead "it cannot be a determiner, since it is not conservative", one would have made the claim true by never letting it be tested.

Richard Zuber has described words in Polish that are related to "only" in meaning, and he takes them for determiners that are not conservative. [We have not read his article][^zuber]. One would have to ask about these words what was asked about "only": whether they go with names, on top of determiners, and with verbs.

[^zuber]: *Read through* von Fintel and Matthewson, page 163. They quote its conclusion: "even though natural languages have non-conservative determiners, the class of such determiners is still very restricted."

## "Many"

The most famous candidate was found by Dag Westerståhl in 1985:

> *Many Scandinavians have won the Nobel Prize in literature.*

One can hear this as true. But of all Scandinavians those who have won the prize are a tiny part, and nobody would call a few people out of many millions "many of the Scandinavians". So with what have they been compared? [One way to understand the sentence is this][^westerstahl]: many of the *winners* of the prize were Scandinavians.

[^westerstahl]: *Read through* von Fintel and Matthewson, page 163, who report this observation from Westerståhl's article. They speak of "the relevant reading", since the sentence has others.

Then the set that is looked at is the second one, the winners. "Many" would keep to that set, and not to the Scandinavians.

Here the answer that was given for "only" is not so easily available. "Many" stands where determiners stand, though it also has uses that "every" lacks, as in *the many fish* and *too many fish*. [Von Fintel and Matthewson][^genuine] write that such cases are "genuine problems for the strong conservativity universal", and that they are still being investigated. Others hold that [there are independent reasons][^independent] for not counting the supposed exceptions as determiners.

[^genuine]: *Read.* Page 163, written in 2008.

[^independent]: *Read.* So write Tyler Knowlton, John Trueswell and Anna Papafragou in 2022, page 367, [open here](https://platform.openjournals.nl/PAC/article/download/21748/23450/53448). They refer to several works, among them two by Maribel Romero on "many", which we have not read.

One can also defend a weaker claim. If the sentence really means what Westerståhl heard, the word keeps to one of its sets after all, but to the second. Edward Keenan saw "the whiff of generality" in this: perhaps every such word keeps to *one* of its two sets.

:::pause
If a relation may keep to its first set or to its second, does the weaker claim still exclude anything? Think of "there are exactly as many $A$ as $B$".
+++
Yes. The relation "there are exactly as many" keeps to neither set, since what lies in $A$ alone counts, and so does what lies in $B$ alone. For an example, let $A$ and $B$ have one element each and nothing in common. The numbers are equal. But $A \cap B$ is empty, and its number is not equal to that of $A$, nor to that of $B$.
:::

And what about a word that keeps to both? Call the *reverse* of $Q$ the relation that says about $(A, B)$ what $Q$ says about $(B, A)$. "Only" is the reverse of "every". That $Q$ keeps to its second set means that its reverse is conservative.

:::atom logic.quantifiers.both-ways | Conservative in both directions
Let $Q$ be a conservative relation between two sets of things. The following are equivalent.

(a) The reverse of $Q$ is conservative as well.

(b) $Q$ is symmetric: $Q(A, B)$ always has the same value as $Q(B, A)$.

(c) $Q(A, B)$ depends [only on what $A$ and $B$ have in common][^both].
:::

[^both]: ![both]
  What is seen by a word that keeps to $A$ and also to $B$: the middle.

*Proof.* Suppose (a). Because $Q$ is conservative, we may replace the pair $(A, B)$ by $(A, A \cap B)$ without changing the verdict. Because the reverse is conservative, we may also cut the first set down to its part in the second, and this gives $(A \cap B, A \cap B)$. Now only the common part is left, which is (c).

Suppose (c). What $A$ and $B$ have in common is what $B$ and $A$ have in common. So (b) holds. And if (b) holds, the reverse of $Q$ is $Q$ itself, and this is conservative. $\blacksquare$

"Some fish swims" is of this kind: it says the same as "some swimmer is a fish". "Every" is not, and so its reverse, "only", *had to* fail. That is no accident of one English word. **A conservative word and its reverse are never both conservative, unless they say the same.**

::drills both

## "30 percent"

Back to the company. In English the two sentences differ in the little words "of the". In French the difference can be [smaller still][^french]:

> *Ce film a été vu par deux tiers des journalistes.* Two thirds of the journalists have seen this film.
>
> *Ce film a été vu par deux tiers de journalistes.* Two thirds of those who have seen this film are journalists.

[^french]: *Read.* Dorothy Ahn and Uli Sauerland, "The Grammar of Relative Measurement", summary for the conference SALT 25 (2015), [open here](https://web.stanford.edu/dept/linguistics/events/salt25/abstracts/salt25_submission_90.pdf). The first example with the company is theirs too, with 30 percent in both sentences and without a village. They add examples from German, Korean and Mandarin. For Mandarin they say that one and the same sentence can have both readings.

The first of each pair measures the common part against the set of the noun: all the locals, all the journalists. Dorothy Ahn and Uli Sauerland call the first the conservative and the second the *reversed* reading. The second measures against the other set: all who were hired, all who saw the film. In English, they say, the reversed reading is much more restricted, and in all the languages they looked at the noun has to be in focus, which in English one hears as a stress.

:::recall guess

:::pause
Does the sentence "the company hired 30 percent locals" keep to its first set, the locals, to its second, the people hired, or to neither?
+++
To the second. Whoever knows which of the people hired are locals knows whether it is true. How many other locals there are does not matter. So it is conservative from the other end, like "many Scandinavians".

This answers the question from the beginning: the sentence that can be checked by looking at the locals alone is the other one, with "of the".
:::

Is this now the exception? [The summary by the two authors][^structure] does not speak about the claim. It proposes that the two sentences are built differently, although they look so much alike. In "30 percent of the locals" the number and the noun belong together and make one phrase. In "30 percent locals" the number belongs, in what we understand, to the whole statement about hiring, and the stress on *locals* says what is being compared: roughly, "of those whom the company hired, 30 percent were *locals*". If so, one can say that "30 percent" is no counterexample. It does not make a phrase with "locals" in the way in which "every" makes one with "fish".

[^structure]: *Read.* From the same summary. That the claim about determiners could then be kept is our conclusion, not theirs. A longer article by the two appeared in *The Linguistic Review* in 2017, [here](https://doi.org/10.1515/tlr-2017-0001). It is not open, and we have not read it. Its title speaks of "a syntax of non-conservative construals", so it does call this reading non-conservative.

## Three ways to answer an exception

Whoever defends a general claim against an example has only a few moves, and we have now seen three:

- **It is not one of them.** "Only" is no determiner.
- **It is not built as it looks.** In "30 percent locals" the number does not belong to the noun.
- **The claim was too strong.** Perhaps every such word keeps to one of its two sets, and not always to the first.

Each of them can be right, and each can be abused. The first two keep the claim and pay with a statement about grammar, which has to be supported by something else than the wish to keep the claim. The third gives up something. How much is left can be counted.

::drills moves

## Languages without such words

There is another doubt, and it goes deeper. Not every language seems to have words like "every". Barwise and Cooper had claimed in 1981 that all languages do. Von Fintel and Matthewson collect [what has been said against it][^lack]: Mohawk, Navajo, Warlpiri and several others have been described as lacking determiners of this kind, or phrases of the kind of "every fish". Matthewson herself studied St'át'imcets, a Salish language of British Columbia. There a word for "all" cannot be combined directly with a noun, and an article always has to come between:

> *tákem i syáqts7a q'weláw'em.* All the women picked berries.

[^lack]: *Read.* Pages 164 and 165. The example is simplified here: the 7 stands for a glottal stop, and the article has two parts, one before the noun and one behind it. Each of these descriptions comes from different authors, and some are disputed among them.

:::pause no
Suppose that a language has no determiners at all. Is it a counterexample to "every determiner in every language is conservative"?
+++
No. The sentence says something about each determiner of the language, and there is none. It is true of this language in the same way in which "every fish swims" is true of a pond without fish.

What such a language refutes is the *other* claim, that every language has determiners. The two are easily mixed up. The first would even be true if no language had any.
:::

So "only", "many" and "30 percent" threaten one claim, and the languages without determiners another. For this other one, von Fintel and Matthewson see a consensus that it is not correct. But these languages may say the same things by other means. [In a survey of 33 languages][^thirty-three] all had words for "all" and for "some", of whatever kind.

[^thirty-three]: *Read through* von Fintel and Matthewson, pages 165 and 166, who report a survey by Matthewson (2004). About two thirds of the languages seemed to have no word for "most" or the like. But grammar books often fail to mention such a word, and it turns up on a closer look, for example as a noun meaning "majority".

## Where this leaves the claim

Von Fintel and Matthewson wrote in 2008 that the claim may be ["fraying at the edges"][^fraying]. Romoli called it at about the same time "a robust and accepted generalization, which has persisted through the years, despite putative counterexamples". Romoli does not say here which counterexamples he means. How much an example weighs depends on whether it can also be understood in another way, and there one may differ without disagreeing about any fact of a language.

[^fraying]: *Read.* Von Fintel and Matthewson, pages 163 and 164. They go on that the investigation of the limits "is still a promising avenue of research". And Jacopo Romoli, "Toward a structural account of conservativity", page 374, [open here](https://ojs.ub.uni-konstanz.de/sub/index.php/sub/article/download/478/411/).

We do not decide it. But one can say what would refute the claim. It would take a word that behaves in every respect like "every", in a sentence that cannot reasonably be taken apart in another way, and that is not conservative. If it keeps to neither of its two sets, the weaker claim falls with the stronger one.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- With a percentage, ask: of what?
- Before you accept an exception, ask whether it belongs to the kind of thing that the claim is about. Before you reject it, ask whether you have a reason that does not come from the claim.
- "All of them are so" and "there are some" are two claims. Where there are none, the first holds and the second fails.
- If a claim falls, look for the weaker one that still stands, and ask what it excludes.
:::

## Problems

:::write one-thousand-and-eight proof | What the weaker claim still excludes
In a world with two things there are 65,536 relations between two sets of things, and 512 of them are conservative.

1. How many are there whose reverse is conservative?
2. How many are conservative in both directions?
3. How many keep to at least one of their two sets? Compare with 65,536.
+++ hint
For the second question use that such a relation depends only on $A \cap B$. How many sets can $A \cap B$ be?
+++
1. Reversing twice changes nothing. So reversing pairs the conservative relations off with those whose reverse is conservative, one with one, and there are 512.

2. Such a relation depends only on $A \cap B$, and conversely each relation that does is conservative in both directions. The set $A \cap B$ can be each of the four subsets of the world, and for each of them we choose yes or no. So there are $2^4 = 16$.

3. The sixteen have been counted twice in $512 + 512$. So there are $1024 - 16 = 1008$. That is still less than one in sixty of all 65,536 relations. The weaker claim is weaker, but far from empty.
:::

:::write many proof | A model of "many"
Let the world be finite, and let "many $A$ are $B$", in the reading of Westerståhl's sentence, mean that at least a quarter of the $B$ are $A$: $4 \cdot |A \cap B| \ge |B|$.

1. Show that this relation keeps to its second set: its value for $(A, B)$ is the same as for $(A \cap B, B)$.
2. Show by an example that it does not keep to its first set.
3. With "at least a quarter of the $A$ are $B$" instead, which set does it keep to? What would the sentence about the Nobel Prize then say?
+++ hint
For the second part choose $A$ with one element, and let $B$ contain it and enough others.
+++
1. $(A \cap B) \cap B = A \cap B$, so neither $|A \cap B|$ nor $|B|$ changes.

2. Let $A = \{1\}$ and $B = \{1, 2, 3, 4, 5\}$. Then $4 \cdot 1 < 5$, and the relation fails for $(A, B)$. But $A \cap B = \{1\}$, and for $(A, A \cap B)$ it says $4 \cdot 1 \ge 1$, which is true.

3. To the first. The value depends on $|A \cap B|$ and $|A|$, and both stay as they are if $B$ is replaced by $A \cap B$. The sentence would then say that at least a quarter of all Scandinavians have won the prize.

The limit of a quarter is of course an invention. What counts as many depends on the case. But the argument is the same for every other limit between nothing and all.
:::
