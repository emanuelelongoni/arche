---
id: dev.set.choice.climb.four-numbers-at-most
title: How does one go on after infinitely many steps?
status: draft
commission: the reading "how-one-goes-on" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.climb.four-numbers-at-most/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

The set $\lbrace1,2,3\rbrace$ has eight subsets. Write beside each of them one of the numbers $1,2,3$, as you like.

I claim that I can find two of your sets, *one inside the other, with the same number beside them, and this number lies in the larger set and not in the smaller one.* And I shall look at no more than four of your eight numbers.

::live choice/eight-names

Write new numbers and let me look again. You may try to make it impossible.

:::write guess line | How do I choose?
I do not guess. After each look I know which set I want to see next. Watch a round or two, and say how I find the next set.
:::

It matters that I may look at one number before I name the next set. If I had to say beforehand which sets I want to see, [I should need all eight][^eight].

[^eight]: For each single set one can write numbers beside the seven others in such a way that no two of these seven do what I claim. Let $S$ be the one set that I do not see. Write beside each other set $T$ the smallest number that lies in exactly one of $S$ and $T$. If two sets $A\subsetneq B$ did what I claim, their number $x$ would lie in $B$ and not in $A$. Beside $B$ this means that $x$ does not lie in $S$, and beside $A$ that it does.

  Three looks are not enough either, however cleverly one asks. You only have to answer each new question with a number that you have not named yet. For three looks there are enough numbers. Then no two of the sets that I have seen have the same one.

## The next set is the old one and its number

First I look at the empty set. You have written $2$, say. Then I look at $\lbrace2\rbrace$. Beside it you have written $3$, and I look at $\lbrace2,3\rbrace$. *I always add the number that I have just read.*

This cannot go on for long. The sets grow, and after three steps nothing is left that could be added. So at some moment you name a number that lies in the set already. It did not always lie there. At some earlier step I have added it, and I added it because it stood beside the set that I had then. So these are the two sets: the one before this number came in, and the one of now.

:::pause
Beside $\varnothing$ stands $2$, beside $\lbrace2\rbrace$ stands $3$, and beside $\lbrace2,3\rbrace$ stands $2$. Which two sets do I show?
+++
The sets $\varnothing$ and $\lbrace2,3\rbrace$. Beside both stands $2$, and $2$ lies in the second and not in the first. I have looked at three numbers only.
:::

For three numbers this is a game. Let us now take *all natural numbers*, or all real numbers, and write beside every set of them one of them. Are there again two sets, one inside the other, with the same number, or, as we shall say, with the same *name*? With finitely many numbers I could rely on the fact that they run out. With infinitely many I can add a new number in each of the steps $0,1,2,\dots$, and perhaps I never read one that I have already.

Or so it seems.

## After all of these steps

In a town without dead ends [a signpost on every square](/read/dev.set.choice.dependent.town-without-dead-ends) was enough for an endless walk. But no signpost says what comes after the whole walk. Here we have more. Something stands beside every *set*.

Take this rule for sets of natural numbers. [It names the smallest even number that the set lacks.][^rule] If no even number is missing, it names the smallest odd number that is missing. If nothing at all is missing, it names $0$.

[^rule]: In signs, $f(A)$ is the least element of $E\setminus A$ if $A$ does not contain the set $E$ of the even numbers. It is the least element of $\mathbb N\setminus A$ if $E\subseteq A\ne\mathbb N$, and $f(\mathbb N)=0$.

Begin with the empty set. The rule names $0$, then $2$, then $4$. This goes on for ever, and I never come to an odd number. Is that the end?

It is not, if one asks the right question. Do not ask what comes after the last step. There is no last step. Ask what the rule says to *everything that has been collected so far*. This is a set, the set of all even numbers, and the rule names a number for every set. Here it is $1$.

So after infinitely many steps the number $1$ comes, and then $3$, and $5$. [And after these too][^past] one can ask again. Now everything has been collected, and the rule names $0$. This is there already, and the climb is over. So here too there are two sets with the same name, $\varnothing$ and the set of *all* natural numbers.

Below is the same climb, and two others. The third rule brings one endless row after the other, and the rows have no end either. Where does it stop?

::live choice/past-the-end

:::pause
Where does the third climb stop?
+++
After infinitely many endless rows only $0$ is missing. So $0$ comes, and then the climb is over.
:::

It does not matter how wild a climb has become. What has been collected is always one set, and the rule has a name for it.

[^past]: ![past]
  The climb for this rule. The number $1$ comes directly after no single number. It comes directly after a *set*.

:::pause
Which elements of the row $0,2,4,\dots,1,3,5,\dots$ have no direct predecessor?
+++
Two of them, $0$ and $1$. Before $0$ there is nothing. Before $1$ there are infinitely many numbers and among them no last one. Every other number comes directly after another one.
:::

What we have collected stands in a certain order, and in this order there is always a *next*: of what is still to come, something comes first. This deserves its name.

:::atom set.choice.well-order | Well-ordered sets and their initial parts
A total order on a set $W$ is a *well-ordering* if every non-empty subset of $W$ has a least element. One calls $W$ with this order *well-ordered*.

An *initial part* of $W$ is a subset $A$ that contains with each element all smaller ones. For $x\in W$ let $W_{<x}$ be the set of all elements smaller than $x$. This is an initial part, and $x$ does not belong to it.

In a well-ordered set every initial part $A\ne W$ has the form $W_{<x}$ for exactly one $x$, namely the least element outside $A$.
:::

An order is *total* if of any two different elements one is the smaller. The natural numbers are well-ordered, [and much rests on this](/read/dev.set.numbers.least.nobody-in-the-middle). So is the row above. The integers in their usual order are not, for they have no least element.

::drills orders

## Two people with one rule never part

Now let $X$ be any set, and let $f$ be a rule that names an element $f(A)$ of $X$ for every subset $A$. *A climb* with this rule is a subset $A$ of $X$ with a well-ordering in which every element is the one that the rule names for all before it:
$$f(A_{<x})=x\quad\text{for every }x\in A.$$

The empty set is a climb.

:::pause
Take the rule from above that names the even numbers first. Is $\lbrace0,2,4\rbrace$ a climb with a suitable order? Is $\lbrace0,1,2\rbrace$? And is the set that consists of all even numbers and of $1$?
+++
The first is one, in the order $0,2,4$, and the third is one too, with $1$ at the end.

The second is none. In it $1$ would have to stand after *all* even numbers, for only then does the rule name $1$. The climbs with this rule are exactly the beginnings of the row $0,2,4,\dots,1,3,5,\dots$
:::

Suppose that two people climb by the same rule, each for themselves. If one of them has not taken any step, there is nothing to compare. Otherwise both begin with $f(\varnothing)$. As long as they have collected the same things in the same order, the rule tells both of them the same. They could part only at a first place, since the orders are well-orderings, and at a first place they cannot part. So [one of the two climbs is the beginning of the other][^parallel].

[^parallel]: ![parallel]
  Two climbs with the same rule. What they have in common is a beginning $C$ of both. If both went on after $C$, both would go on with $f(C)$, and then this element too would be common to both.

Let us say this exactly, since it is the heart of the matter. Let $A$ and $B$ be climbs, and let $C$ be the set of all $x$ that lie in both and have the same elements before them, in the same order. Then $C$ is an initial part of $A$ and of $B$, for whoever stands before an element of $C$ has the same elements before it in both climbs too. Suppose that it is neither the whole of $A$ nor the whole of $B$. Let $a$ be the first element of $A$ outside $C$, and $b$ the first element of $B$ outside $C$. Then
$$a=f(C)=b,$$
and before this element there stands in both climbs the same, namely $C$. So it belongs to $C$, against its choice.

Now take *all* climbs together. Nobody has to carry them out. Two of them never contradict each other, and so their union $W$ is a set with an order. Is this again a climb? For this it must be well-ordered.

:::pause no
Let well-ordered sets $A_0\subseteq A_1\subseteq A_2\subseteq\dots$ be given, each with the order that it has in the next one. Is their union always well-ordered?
+++
No. Let $A_n=\lbrace-n,\dots,-1,0\rbrace$ with the usual order. Each is finite and so well-ordered. Their union consists of all integers from $0$ downwards, and it has no least element. *New elements have come in below.*
:::

With climbs this cannot happen, because one is always the *beginning* of the other. New elements come in only at the end. Take a non-empty part of $W$ and in it some element $s$. It lies in a climb $A$, and everything that stands before $s$ in $W$ lies in $A$ as well. So the least element can be looked for in $A$, and there it is.

So $W$ is a climb, and it is the longest. What does the rule say to $W$? If $f(W)$ were something new, we could put it at the end and should have a longer climb. So $f(W)$ lies in $W$ already.

:::atom set.choice.climb | Zermelo's climb
Let $X$ be a set, and let $f$ be a map that assigns to every subset of $X$ an element of $X$. Then there is exactly one subset $W\subseteq X$ with a well-ordering such that

(a) $f(W_{<x})=x$ for every $x\in W$,

(b) $f(W)\in W$.

The axiom of choice is not used.
:::

That there is [only one][^one] was the first thing that we saw: two people with the same rule do not part. And nobody had to count how many steps there are. The climb may be longer than every sequence. It is complete because nothing can be added.

[^one]: Let $V$ be another such set. It is a climb, and so a beginning of $W$. If it were not the whole of $W$, it would be $W_{<x}$ for some $x\in W$. Then $f(V)=x$ does not lie in $V$, against (b).

::drills climbs

## Two sets with the same name

Now the game can be played with any set $X$. Let a name from $X$ stand beside every subset of $X$. Climb with this rule, and come to $W$. The name of $W$ is an element $x$ that is there already. And when $x$ came in, it was the name of all that stood before it. So $W_{<x}$ and $W$ have the same name.

:::atom set.choice.two-sets | Two sets with the same name
Let $X$ be a set, and let $f$ assign to every subset of $X$ an element of $X$. Then there are subsets $A\subsetneq B$ of $X$ with $f(A)=f(B)$ and $f(A)\in B\setminus A$.

So there is no injective map from the set of all subsets of $X$ to $X$. The axiom of choice is not used, and $A$ and $B$ are given by a rule.
:::

If you have read about [the sets that are missing in every list](/read/dev.set.match.missing-set.never-on-the-list), you know Cantor's theorem that a set is always smaller than the set of its subsets. Here it is again, on another way. The diagonal needs one line and shows that some two sets have the same name. The climb needs more, and it *points at two*, one inside the other.

## Nothing is left over

So far the rule was given. Now let us choose one that serves us.

Let $X$ be a non-empty set, and suppose that we have a choice function $c$ that picks an element from every non-empty subset of $X$. Let the rule name *the chosen element of what is left*:
$$\begin{aligned}f(A)&=c(X\setminus A)\quad\text{if }A\ne X,\\f(X)&=c(X).\end{aligned}$$

:::pause
Where does this climb end?
+++
Only when nothing is left. As long as $A$ is not the whole of $X$, the rule names an element outside $A$, and so something new. But at the end it names something that is there already. So $W=X$.
:::

With this the whole of $X$ stands in a row, and the row is well-ordered.

:::atom set.choice.what-is-left | One choice function well-orders its set
Let $X$ be a non-empty set, and let $c$ be a choice function on its non-empty subsets, so $c(A)\in A$ for each non-empty $A\subseteq X$. No other form of choice is used. Then there is a well-ordering of $X$ in which every $x\in X$ is the element that $c$ chooses from the set of all elements that do not come before $x$.

With the axiom of choice there is such a function $c$ for every non-empty set. So every set can be well-ordered.
:::

This is Ernst Zermelo's [theorem of 1904][^zermelo], the *well-ordering theorem*. Think of what it says about the real numbers. They can be put in a row in which every non-empty part has a first element. Not in the usual order, of course, for there even the numbers larger than $0$ have no first one. It is some other order. [Without any axiom of choice one cannot prove that there is one][^norule]. But one choice function for the non-empty sets of real numbers is enough, and the climb builds the order from it.

See how little of the axiom has been used. It speaks *once*, before the first step, and gives the function $c$. From then on everything follows a rule, and nobody decides anything on the way, however long the way is.

[^zermelo]: This proof is in essence the one that Zermelo gave in 1904, on three pages. It was attacked at once, because of the choice function, and in 1908 he answered with a second proof and with axioms for the theory of sets.

[^norule]: This is quoted: if the usual axioms without choice are free of contradictions, one cannot prove from them that the real numbers can be well-ordered.

:::recall guess
The next set was the old one together with the number beside it. The same sentence, read for *every* set that has been collected, and not only for the last step, leads past every limit.
:::

::drills left

Here the rule took anything that was left. It may also be more demanding and take only something *larger*. Then it may have to stop although something is left, and this gives [a second great theorem](/read/dev.set.choice.one-function.two-heaps).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To go on after infinitely many steps, do not ask for the last step. Ask what the rule says to the set of all that has been collected.
- A total order is a well-ordering if every non-empty part has a least element in it.
- Two people who climb by the same rule never part. So all climbs together are one climb, and it ends only where the rule names something that is there already.
- If every subset of $X$ has a name in $X$, two sets, one inside the other, have the same name.
- A choice function for the non-empty subsets of $X$ gives a well-ordering of $X$. So with the axiom of choice every set can be well-ordered.
:::

## Problems

:::write memory proof | From memory
Let $f$ assign to every subset of $X$ an element of $X$. Prove that of two climbs with this rule one is an initial part of the other.
+++ hint
Look at what the two have in common, and at the first element after it on each side.
+++
Let $A$ and $B$ be climbs, and let $C$ be the set of all $x\in A\cap B$ that have the same predecessors in $A$ as in $B$, in the same order.

$C$ is an initial part of $A$ and of $B$. For let $x\in C$, and let $y$ come before $x$ in one of them. Then $y$ comes before $x$ in the other too, and what stands before $y$ is the same in both, since it is the part before $y$ of the common set of predecessors of $x$. So $y\in C$.

Suppose that $C\ne A$ and $C\ne B$. Let $a$ be the least element of $A$ outside $C$, and $b$ the least element of $B$ outside $C$. Then $C=A_{<a}=B_{<b}$, and the orders agree on $C$. As $A$ and $B$ are climbs, $a=f(C)=b$. So this element lies in both, with the same predecessors in the same order, and so in $C$. This is a contradiction. So $C=A$ or $C=B$.
:::

In the last problem one climbs among the real numbers, and upwards as long as what has been collected is bounded above. The steps may become as small as they like. The answer may surprise you.

::problem x.set.choice.small-steps
