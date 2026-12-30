---
id: dev.ling.quantity.counted.sixty-five-thousand
title: How many words like "every" could there be?
status: draft
commission: the reading "how-many" of the inquiry "quantity" in docs/proposals/levels (tree language), a first sample in linguistics; see docs/proposals/linguistics/README.md
checks: dev.ling.quantity.counted.sixty-five-thousand/checks/
mathematics: dev.ling.quantity.counted.sixty-five-thousand/mathematics.yaml
assumes: []
---

Invent a word. It should stand where "every" stands, in "every fish swims", and you may decide freely when a sentence with it is true. To make it easy, let the world be as small as it can be: it contains exactly one thing, say a coin.

Then there are only four situations to decide about. The coin may be a fish and not swim, or be a fish and swim, or swim without being a fish, or do neither. In each of them your word says yes or no. "Every fish swims" says no in the first and yes in the other three.

Two possibilities for each of four situations: that makes $2 \cdot 2 \cdot 2 \cdot 2 = 16$ words. [They are all in the picture][^sixteen], and nobody can invent another one for this world.

[^sixteen]: ![sixteen]
  One column for each word, one row for each place of the coin: fish only, both, swimmer only, neither. Dark means yes. In the shaded columns the last two rows agree. There are eight.

:::write guess line
In a world with two things instead of one, how many such words are there? Write down a guess before you calculate.
:::

## Words that keep to the fish

Some of these words are of a special kind. "Every fish swims" says the same as "every fish is a fish that swims", and so do "some" and "no" in the same place. "Only fish swim" does not say the same as "only fish are fish that swim". Words of the first kind are called [conservative][^conservative].

[^conservative]: Let a word stand for a relation $Q$ that says yes or no to each pair $(A, B)$ of sets of things. It is *conservative* if $Q(A, B)$ always has the same value as $Q(A, A \cap B)$. Then it depends only on which elements of $A$ lie in $B$ and which do not. This is shown in [What does "every" say about two sets?](/read/dev.ling.quantity.every.who-swims)

Such a word cannot tell a coin that only swims from a coin that does neither, for the coin is not a fish in both cases. So in the picture its last two rows agree. Three rows can be chosen freely, and $2 \cdot 2 \cdot 2 = 8$ of the sixteen words are conservative. It is one half.

For a larger world one counts in the same way, only with more patience.

:::atom logic.quantifiers.counted | How many relations are conservative
In a world with $n$ things there are

(a) $4^n$ pairs of sets of things, and $2^{4^n}$ relations between two such sets,

(b) $2^{3^n}$ conservative relations among them.
:::

*Proof.* To give a pair $(A, B)$, [walk through the things][^places] and say of each one where it belongs: in $A$ alone, in both, in $B$ alone, in neither. Four possibilities, $n$ times, make $4^n$ pairs. A relation says yes or no to each pair, so there are $2^{4^n}$ of them.

[^places]: ![places]
  Four places for each thing. Whoever does not look outside $A$ cannot tell the two on the right apart, and then three are left.

A conservative relation is asked less. All that counts is which things lie in $A$ alone and which in both, and "in $B$ alone" and "in neither" are one and the same for it. So each thing has three places, and there are $3^n$ cases to decide. In each of them we may say yes or no freely, and whatever we say gives a conservative relation. That makes $2^{3^n}$. $\blacksquare$

| Things | Relations | Conservative ones |
|--:|--:|--:|
| 1 | 16 | 8 |
| 2 | 65,536 | 512 |
| 3 | 18,446,744,073,709,551,616 | 134,217,728 |

:::recall guess

[Two things are enough][^toy] for more than sixty-five thousand words, and only one in 128 of these is conservative.

[^toy]: *Read through* Kai von Fintel and Lisa Matthewson, "Universals in semantics" (2008), [open here](http://web.mit.edu/fintel/fintel-matthewson-2008-universals.pdf), note 32 on page 162. They take the two numbers for a "toy universe of 2 individuals" from Keenan and Stavi (1986). Here they are derived again.

::drills count

:::pause
Is this fair? Among the 65,536 there are words that treat the two things differently, such as "the first one is a fish". Words like "every", "some" and "most" do not do that, though "my" and "this" do.
+++
It is a good objection. Let us keep only those relations that count and do not care *which* things they count. The verdict may then depend only on the numbers of things in $A$ alone, in both and in $B$ alone. With two things there are $1024$ such relations, and $64$ of them are conservative. (One of the problems at the end asks for the reason.)

So the share is now one in sixteen. In a larger world it is again much smaller.
:::

## The claim

Now one can see how much the following sentence says. [It is one of the best-known claims][^claim] about the meanings of words in all languages:

> "Every determiner in every natural language is conservative."

[^claim]: *Read.* Von Fintel and Matthewson, page 161, sentence (17). They ascribe it to Jon Barwise and Robin Cooper (1981), who in fact claimed more. In this form it is also called the *conservativity universal*. Jacopo Romoli gives it, with Keenan and Stavi (1986) as its source, for "extensional determiners in all languages".

A *determiner* is a word like "every", "some", "no" and "most" that is put before a noun and makes one phrase with it: *every fish*, *most fish*. There are thousands of languages, and a single determiner in one of them could break the rule.

And it would not have to be something odd. Von Fintel and Matthewson give the example of [a word "allnon"][^allnon], so that "allnon students smoke" means that all who are not students smoke. "This is a perfectly plausible thing to want to say", and we just said it. Or think of a word for "exactly as many", so that "blick fish swim" is true if there are as many fish as swimmers. [Such things are easy to express][^express]. What is claimed is that no language has made a determiner of them.

[^allnon]: *Read.* Page 162. The example is from Gennaro Chierchia and Sally McConnell-Ginet (1990). The authors write that as far as they know no language has a determiner with this meaning.

[^express]: *Read.* On the same page the authors name "more As than Bs" and "exactly as many As as there are Bs", and say that it is crucial that these meanings can be expressed in other ways.

Two warnings belong to this claim.

**The share is not a probability.** That one word in 128 is conservative does not mean that a determiner would have been conservative "with probability one in 128". Words are not drawn from a bag. The number shows that conservative relations are special, and not how unlikely it is that people prefer them.

**It must be able to fail.** If one decided to call a word a determiner *only if* it is conservative, the claim would be true and empty. [It is of interest only][^definitional] if one can tell by other signs, by how a word combines with others, what a determiner is. Then one can go and look.

[^definitional]: *Read.* Page 161: the universal "is of course only interesting if it is not taken as definitional, if the category of determiner is identified on independent grounds".

::drills claim

## A machine that makes them all

How does one get hold of all conservative relations, without testing thousands? The ear test itself will do it. It says a sentence twice, "every fish is a fish that swims". Let us do this with *any* relation, whether it passes the test or not, and look at what comes out.

Take the invented "blick". "There are as many fish as swimmers" becomes "there are as many fish as fish that swim". If there are finitely many fish, this can only be if all of them swim. So out comes "every".

Take "only". "Only fish are fish that swim" is always true. Out comes a word that says yes to everything.

:::atom logic.quantifiers.copied | Say the noun twice
For a relation $Q$ let $Q^c$ be the relation with

$$Q^c(A, B) \quad\text{if and only if}\quad Q(A, A \cap B).$$

(a) $Q^c$ is conservative, whatever $Q$ is.

(b) $Q^c = Q$ if and only if $Q$ is conservative.
:::

*Proof.* To see that $Q^c$ is conservative, put $A \cap B$ in the place of $B$. Then $Q^c(A, A \cap B)$ says $Q(A, A \cap (A \cap B))$. But $A \cap (A \cap B)$ is $A \cap B$, so this is $Q(A, A \cap B)$, which is $Q^c(A, B)$. This is (a). And (b) is the definition of a conservative relation, read aloud. $\blacksquare$

So [the machine][^machine] takes any of the 65,536 relations and gives back one of the 512, and those 512 it leaves alone. Doing it twice is the same as doing it once.

[^machine]: ![machine]
  What goes in, and what comes out. "As many" and "equal" both become "every", if the sets are finite. "Only" becomes a word that is always true.

::drills machine

Keep this machine in mind. For us it is a way of calculating. [Some linguists think][^romoli] that something like it is at work whenever we understand a sentence with such a word.

[^romoli]: This idea, and what experiments say about it, is in [Is there a reason why no language has such a word?](/read/dev.ling.quantity.learned.gleeb)

## What "every" and "some" can build

There is a second way to get them all. Begin with "every" and "some". Allow adjectives that pick out some of the things, as in "every red fish", and allow "and", "or" and "not". For instance, "some fish swims and not every fish swims" is a relation between the fish and the swimmers, and so is "every red fish swims or no fish swims". What can be built?

:::atom logic.quantifiers.built | What can be built from every and some
On a finite set, a relation between two sets is conservative if and only if it can be made from relations "every $A$ that is $C$ is $B$" and "some $A$ that is $C$ is $B$", with any sets $C$, by "and", "or" and "not".
:::

One half is quickly seen. The two kinds of relations are conservative, for nobody has to look outside $A$ to decide about the red fish. And "and", "or" and "not" only combine verdicts that have already been reached.

For the other half choose adjectives that fit [a single thing][^single], $C = \{e\}$. "Some $A$ that is $e$ is $B$" says that $e$ is in $A$ and in $B$. "Not every $A$ that is $e$ is $B$" says that $e$ is in $A$ and not in $B$. And if both of these are denied, $e$ is not in $A$. So one can ask about each thing in turn, and describe with "and" and "not" exactly one case: these are in $A$ alone, those are in both, and the others are not in $A$. A conservative relation is a list of the cases to which it says yes. Join them with "or", and it is built. If the list is empty, take "some $A$ that is $C$ is $B$" for the empty set $C$, which is never true. $\blacksquare$

[^single]: That a language has an adjective for each single thing is of course not the case. The theorem speaks of sets, and it says what could be built and not what anybody would say.

:::pause no
So whoever has "every", "some", adjectives such as "red", "and", "or" and "not" will never leave the conservative relations, however long the words become. Does this explain why determiners are conservative?
+++
Not by itself. It shows that this property is kept, once one begins with "every" and "some". (The adjectives matter here. "Every non-fish swims" is the word "allnon" again.) But why begin there? Whoever begins with "only" and "some" never leaves the relations that keep to the *second* set, by the same argument.

One can turn it into an explanation, by adding that the human language faculty has only such beginnings and only such ways of building. Knowlton, Trueswell and Papafragou [report this idea][^primitives] and refer to Keenan and Stavi for it. Then the question has moved: why are the beginnings of this kind?
:::

[^primitives]: *Read.* Knowlton, Trueswell and Papafragou, "New evidence for the unlearnability of non-conservative quantifiers" (2022), pages 367 and 368, [open here](https://platform.openjournals.nl/PAC/article/download/21748/23450/53448). In their words it might be that only "conservative relations and conservativity-preserving operations are part of the primitives out of which determiner meanings can be constructed". They name other explanations beside it.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To see how much a claim about all words says, count the words that there might have been.
- To count relations, first count the cases they have to decide. The number of cases stands in the exponent.
- Whoever looks at less has fewer cases to decide: three places for each thing instead of four.
- A small share is not a small probability.
- A claim about a kind of word says something only if the kind can be recognised without the claim.
- To see what an operation does, do it twice. If the second time changes nothing, everything that comes out already has the property.
:::

## Problems

:::write counting-words proof | Words that only count
A relation *only counts* if its verdict on $(A, B)$ depends only on three numbers: how many things are in $A$ alone, how many in both, and how many in $B$ alone. The world has $n$ things.

1. How many possibilities are there for the three numbers, if $n = 2$? How many relations are there that only count?
2. Show that for every $n$ there are $\frac{(n+1)(n+2)}{2}$ possibilities for the first two numbers. How many conservative relations are there that only count?
+++ hint
For the second question: if there are $k$ things in $A$, how many ways are there to split $k$ into the number in $A$ alone and the number in both?
+++
1. The three numbers are natural numbers with a sum of at most $2$. With sum $0$ there is one possibility, with sum $1$ there are three, and with sum $2$ there are six: $(2,0,0)$, $(0,2,0)$, $(0,0,2)$, $(1,1,0)$, $(1,0,1)$, $(0,1,1)$. Together this makes ten. Each of them occurs, and for each we choose yes or no, so there are $2^{10} = 1024$ relations.

2. If $A$ has $k$ elements, the number in $A$ alone can be $0, 1, \ldots, k$, and the number in both is what is left. These are $k + 1$ possibilities, and each of them occurs. Here $k$ goes from $0$ to $n$, so there are $1 + 2 + \cdots + (n+1) = \frac{(n+1)(n+2)}{2}$ in all.

A relation that only counts and is conservative depends on these two numbers alone, and every choice of yes or no for each possibility gives one. So there are $2^{(n+1)(n+2)/2}$ of them. For $n = 2$ this is $2^6 = 64$.
:::

:::write from-memory proof | Count again
Without looking back: how many relations are there between two subsets of a set with $n$ elements, and how many of them are conservative? Prove both answers.
+++
A pair $(A, B)$ is given by saying of each of the $n$ elements whether it lies in $A$ alone, in both, in $B$ alone or in neither. So there are $4^n$ pairs. A relation chooses yes or no for each of them, and there are $2^{4^n}$ relations.

The verdict of a conservative relation depends only on which elements lie in $A$ alone and which in both. Such a pair of disjoint sets is given by one of three answers for each element, so there are $3^n$. Conversely, whatever one chooses for each of these $3^n$ cases gives a conservative relation, since the two sets do not change if $B$ is replaced by $A \cap B$. Different choices give different relations, because each case occurs for some pair $(A, B)$: for disjoint $U$ and $V$ take $A = U \cup V$ and $B = V$. So there are $2^{3^n}$.
:::
