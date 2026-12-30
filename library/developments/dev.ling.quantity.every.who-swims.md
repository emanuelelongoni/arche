---
id: dev.ling.quantity.every.who-swims
title: What does "every" say about two sets?
status: draft
commission: the reading "every" of the inquiry "quantity" in docs/proposals/levels (tree language), a first sample in linguistics; see docs/proposals/linguistics/README.md
checks: dev.ling.quantity.every.who-swims/checks/
mathematics: dev.ling.quantity.every.who-swims/mathematics.yaml
assumes: []
---

Five animals live by a pond: a carp, a trout, a pike, a duck and a cat. It is dark, and you have a lamp that shows you one animal at a time. Somebody says:

> *Every fish is swimming.*

:::write guess line
You know which animals are fish, but not which of the five are swimming. Which of them may you have to look at, to find out whether "every fish is swimming" is true? And which for "only fish are swimming"?
:::

:::pause
Which animals did you choose for the first sentence, and which for the second? Say why the others do not matter.
+++
For the first sentence you look at the carp, the trout and the pike. If one of them is not swimming, the sentence is false. If all three are, it is true, and you can go home without having looked at the duck.

For the second sentence it is the other way round. The fish can do what they like: a fish that swims is no objection to "only fish are swimming", and a fish that rests is none either. You have to look at the duck and the cat.
:::

So "every" and "only" send you to different animals, and with these five they even [divide the animals between them][^pond]. It has been claimed that in all languages of the world the words that take the place of "every" are like it in this: one never has to look at anything but the fish. To understand the claim, the first step is to say precisely what a word like "every" does.

[^pond]: ![pond]
  What the lamp might show. The carp and the trout swim, and so does the duck. The pike is resting on the bottom, and the cat sits on the bank. Then both sentences are false, the first because of the pike and the second because of the duck.

## Two sets and a verdict

In "every fish is swimming" the word "fish" picks out some of the things that there are, and "is swimming" picks out some of them too. Call the two sets $A$ and $B$. Then all that is left for "every" to do is to say yes or no to the pair:

| Sentence | is true if |
|---|---|
| Every $A$ is $B$. | $A \subseteq B$ |
| Some $A$ is $B$. | $A$ and $B$ have an element in common |
| No $A$ is $B$. | $A$ and $B$ have no element in common |
| Most $A$ are $B$. | more elements of $A$ lie in $B$ than outside it |
| Only $A$ are $B$. | $B \subseteq A$ |

This is a decision about what we look at, and it leaves things out. It does not say how a sentence is put together, nor what else one learns when somebody utters it. [But it catches the conditions under which the sentence is true][^most], and with them one can calculate.

[^most]: *A choice.* We take "some" to be true also if all are, and "most" to mean "more than half". And "only fish swim" shall say no more than that nothing else swims, though many people hear in it that some fish does. One can argue about each of these. Which of the five words keep to their first set does not depend on them.

:::atom logic.quantifiers.between | Relations between two sets
Let $E$ be a set, the things that there are. A *relation between two subsets of* $E$ gives each pair $(A, B)$ of subsets of $E$ one of the values true and false. For "the value of $Q$ at $(A, B)$ is true" we write $Q(A, B)$. The *reverse* of $Q$ is the relation that holds for $(A, B)$ if $Q(B, A)$.
:::

Here "only" shows what it is: $B \subseteq A$ is $A \subseteq B$ with the two sets exchanged. **"Only" is the reverse of "every".** The same comparison is made, from the other end.

[Two sets cut the world into four parts][^regions]: what is in $A$ alone, what is in both, what is in $B$ alone, and the rest. Add dots and take them away, and watch which of the sentences notice.

[^regions]: ![regions]
  The four regions. In $A$ alone are the fish that do not swim, in both the fish that swim, in $B$ alone the other swimmers, and outside whatever is neither.

::live regions a=1 ab=2 b=0 rest=2

:::pause
Put more and more dots into the region of swimmers that are not fish. Which of the five sentences can change?
+++
Only the last, "only fish are swimming". It becomes false with the first such dot. The other four stay as they are, however many ducks there are.
:::

::drills places

## Saying it twice

There is a way to test this without a picture, by ear alone. [Say the noun again in the second part][^test]:

- *Every fish swims.* Every fish is a fish that swims.
- *Some fish swim.* Some fish are fish that swim.
- *No fish swims.* No fish is a fish that swims.
- *Most fish swim.* Most fish are fish that swim.

[^test]: *Read.* (This means that we have opened the source itself. *Read through* means that somebody else reports it.) Kai von Fintel and Lisa Matthewson, "Universals in semantics", *The Linguistic Review* 25 (2008), [open here](http://web.mit.edu/fintel/fintel-matthewson-2008-universals.pdf). On page 161 they give this test for six words, with "Every man smokes" and "every man is a man who smokes". The example with the fish is from an article by Tyler Knowlton, John Trueswell and Anna Papafragou.

The second sentence of each pair is clumsy, and it says nothing new. Whoever accepts the one has to accept the other. Now the same with "only":

- *Only fish swim.* Only fish are fish that swim.

This time something has happened. The first sentence is false as soon as a duck swims. The second says that nothing but a fish is a fish that swims, and this cannot be false at all.

:::pause no
A sentence passes the test if the clumsy version is true exactly when the first one is. In a world in which nothing but fish ever swims, "only fish swim" and "only fish are fish that swim" are both true. Does "only" pass, then?
+++
No. The two sentences have to agree in *every* situation, and one duck is enough to part them. That they agree in some situations shows nothing.
:::

What the ear does here can be written down. "Fish that swim" are the elements of $A \cap B$. So the test puts $A \cap B$ in the place of $B$.

:::atom logic.quantifiers.conservative | Conservative relations
A relation $Q$ between two subsets of $E$ is *conservative* if for all $A, B \subseteq E$

$$Q(A, B) \quad\text{if and only if}\quad Q(A, A \cap B).$$
:::

[The word][^word] has nothing to do with politics. A conservative relation keeps to its first set: what else belongs to the second does not count.

[^word]: *Read through* von Fintel and Matthewson, page 161. The property is in an article by Jon Barwise and Robin Cooper (1981), and the name comes from Edward Keenan and Jonathan Stavi (1986). As von Fintel and Matthewson put it, the first set "sets the scene".

The four words pass, and one can see why. $A$ is contained in $B$ exactly if it is contained in $A \cap B$. And the elements that $A$ has in common with $A \cap B$ are the same that it has in common with $B$, so that "some", "no" and "most" find the same thing as before.

## Why the test sees what the lamp sees

We began with a lamp: where does one have to look? Now we have a test for the ear: say the noun twice. Do the two find the same words? They do.

:::atom logic.quantifiers.regions | Two regions decide
For a relation $Q$ between two subsets of $E$ the following are equivalent.

(a) $Q$ is conservative.

(b) If $B$ and $B'$ have the same elements in common with $A$, then $Q(A, B)$ and $Q(A, B')$ have the same value.
:::

*From (a) to (b).* Let $A \cap B = A \cap B'$. The ear test allows us to replace $B$ by $A \cap B$, and this is $A \cap B'$. A second use of the test, backwards, replaces it by $B'$. So $Q(A, B)$ and $Q(A, B')$ have the same value.

*From (b) to (a).* What does $A \cap B$ have in common with $A$? All of itself, and this is exactly what $B$ has in common with $A$. So (b) can be used with $B' = A \cap B$, and it says that $Q(A, B)$ and $Q(A, A \cap B)$ have the same value. $\blacksquare$

So if $Q$ is conservative, and you know [which elements of $A$ lie in $B$ and which do not][^inside], you know the verdict. Which of the other things lie in $B$ is never needed.

:::recall guess

[^inside]: ![inside]
  What a conservative relation can see: the two regions inside $A$. The regions outside are there, but they never change the verdict.

:::note
*One thing is left out.* The world $E$ stays the same here: ducks may start or stop swimming, but none arrive. That a word does not care either how many other things there are is a second property. "Every", "some", "no" and "most" have it too.
:::

::drills test

:::pause
At another pond there is no fish at all. Is "every fish is swimming" true there?
+++
With our table, yes. The empty set is contained in every set, and no lamp will ever show you a fish that does not swim. Many people hesitate to say so, and one can doubt that the table describes them well.

But the doubt does not touch what we have found. Suppose that you prefer to call the sentence false if there are no fish. Then your "every" holds for $(A, B)$ if $A \subseteq B$ *and* $A$ is not empty, and this relation is conservative too. Whether $A$ is empty can be seen without looking outside $A$.
:::

## A word or a kind of word?

"Every", "some", "no" and "most" pass the test, and "only" does not. [One might say][^kinds] that this is no more remarkable than that some words have five letters. What makes it remarkable is a claim that linguists have defended: that *all* words of a certain kind pass, in all languages, and that "only" fails because it is a word of another kind.

[^kinds]: The claim, and what counts as a word of this kind, is looked at in [How many words like "every" could there be?](/read/dev.ling.quantity.counted.sixty-five-thousand)

To judge such a claim one has to know how surprising it would be. Perhaps nearly every relation between two sets is conservative, and then the claim is cheap. So one has to count.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A word like "every" can be read as a question about two sets, answered by yes or no.
- To understand such a word, ask where one has to look before one can answer.
- To test it by ear, say the noun again in the second part: "every fish is a fish that swims".
- A test of this kind has to hold in all situations. One in which the sentences differ is enough to fail.
- "Only" is "every" with the two sets exchanged.
:::

## Problems

:::write more-words short | Four more words
Read each of these as a relation between two subsets of a finite set $E$, and decide whether it is conservative. Give a reason or an example.

1. *All but one* $A$ is $B$: exactly one element of $A$ lies outside $B$.
2. *There are more* $A$ *than* $B$: the set $A$ has more elements than $B$.
3. *At least a third of the* $A$ are $B$.
4. *Not only* $A$ are $B$: some element of $B$ lies outside $A$.
+++ hint
For each of them ask what happens when a thing that is not in $A$ is added to $B$.
+++
1. Conservative. It speaks about $A \setminus B$ alone, and $A \setminus (A \cap B)$ is the same set.

2. Not conservative, if $E$ has at least two elements. For a difference something has to lie in $B$ outside $A$. Take $d \ne e$ in $E$, $A = \{d\}$ and $B = \{e\}$. Then $A$ does not have more elements than $B$, but it has more than $A \cap B = \varnothing$. (If $E$ has a single element, there is no such pair, and the relation happens to be conservative.)

3. Conservative. It compares the number of elements of $A \cap B$ with the number of elements of $A$, and neither changes if $B$ is replaced by $A \cap B$.

4. Not conservative, if $E$ is not empty. For $A = \varnothing$ and $B = E$ it is true. But no element of $A \cap B$ lies outside $A$, so with $A \cap B$ in the place of $B$ it is false. It is the denial of "only". Two verdicts agree exactly if their opposites do, so a relation is conservative exactly if its denial is.
:::

:::write small-fish proof | Every red fish
Let $Q$ be a conservative relation between two subsets of $E$, and let $C \subseteq E$, "the red things". Define a new relation by

$$Q_C(A, B) \quad\text{if and only if}\quad Q(A \cap C, B).$$

If $Q$ is "every", then $Q_C$ is "every red". Show that $Q_C$ is conservative.
+++ hint
You have to compare $Q(A \cap C, B)$ with $Q(A \cap C, A \cap B)$. What do $B$ and $A \cap B$ have in common with $A \cap C$?
+++
The elements that $A \cap C$ has in common with $A \cap B$ are those that lie in $A$, in $C$ and in $B$. The same are the elements that $A \cap C$ has in common with $B$. So
$$(A \cap C) \cap (A \cap B) = (A \cap C) \cap B .$$
Since $Q$ is conservative, its value at a pair depends only on the first set and on what the second has in common with it. Hence $Q(A \cap C, B)$ and $Q(A \cap C, A \cap B)$ have the same value, which means that $Q_C(A, B)$ and $Q_C(A, A \cap B)$ do.

So an adjective does no harm if it picks out some of the things that the noun names, by a fixed set $C$, as "red" does. Not every adjective works like this: a former student is not a student at all, and "every former student smokes" does not pass the ear test.
:::

:::write from-memory proof | The lamp and the ear
Without looking back: a relation passes the ear test, $Q(A, B)$ if and only if $Q(A, A \cap B)$, exactly if its value depends only on $A$ and on what $B$ has in common with $A$. Write the second condition with two sets $B$ and $B'$, and prove both directions.
+++
The second condition means: if $A \cap B = A \cap B'$, then $Q(A, B)$ and $Q(A, B')$ have the same value.

Suppose that $Q$ passes the test, and let $A \cap B = A \cap B'$. Then $Q(A, B)$ has the value of $Q(A, A \cap B)$, which is $Q(A, A \cap B')$, and this has the value of $Q(A, B')$.

Suppose the second condition. The sets $B$ and $A \cap B$ have the same elements in common with $A$, since $A \cap (A \cap B) = A \cap B$. So $Q(A, B)$ and $Q(A, A \cap B)$ have the same value, and this is the test.
:::
