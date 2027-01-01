---
id: dev.set.choice.one-function.two-heaps
title: In how many forms does choice appear?
status: draft
commission: the reading "how-many-forms-choice-appear" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.one-function.two-heaps/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

Two heaps of stones. Which is the larger one? You need not count. Take one stone from each heap, lay the two side by side, and go on until one heap is used up. Then every stone of this heap has a partner in the other. So *of two heaps one always fits into the other.*

For sets, "$X$ fits into $Y$" means that there is an injective map from $X$ to $Y$.

:::write guess line | Any two sets
Take any two sets, as strange and as large as you like. Does one of them always fit into the other? Say what you think, and what becomes of the stones.
:::

With infinite heaps one can go wrong even in simple cases. Let both heaps be $\mathbb N$, and take from the first heap the stones $0,2,4,\dots$ and from the second $0,1,2,\dots$ After all these steps the second heap is used up, and in the first one the odd numbers are left. That does no harm. But now lay $0$ beside $0$, $2$ beside $2$, $4$ beside $4$, and so on. After infinitely many steps nothing is finished. [In *both* heaps the odd numbers are left][^clumsy]. So one has to go on, with $1$ beside $1$. And who says that one is ever done?

[^clumsy]: ![clumsy]
  Infinitely many pairs are made, and infinitely many stones are left on both sides.

## A matching that cannot be continued

We change the question. Do not ask how the matching is made. Ask what a finished one looks like.

A *partial matching* lays some elements of $X$ side by side with some elements of $Y$, each with one partner. It can be continued if on both sides somebody is left. Then one lays these two side by side as well. So

> if a partial matching cannot be continued, one of the two sets is used up, and it fits into the other.

All that we need is a partial matching that cannot be continued. Is there one?

Think of all partial matchings of $X$ and $Y$ at once, and let one of them lie below another if it is a part of it. Two matchings need not be comparable, for instance if they give the same stone different partners. This is [a partial order](/read/dev.grp.order.complete-lattice.wall-of-lamps). In it we look for an element above which there is no other. One calls it *maximal*. It need not be above all others. There is only nothing above it.

A *chain* is a part of the order in which any two elements can be compared, and an *upper bound* of it is an element $u$ such that each member of the chain lies below $u$ or is equal to $u$.

:::atom grp.order.zorn | Zorn's lemma
Let $P$ be a partially ordered set that is not empty. If every chain in $P$ has an upper bound in $P$, then $P$ has a maximal element.
:::

Whoever uses this lemma does three things.

1. *The order is not empty.* Here: the empty matching, in which nobody has a partner yet, is a partial matching.
2. *Chains have upper bounds.* Here: take a chain of partial matchings, and lay all their pairs together. Nobody gets two partners by this. For two pairs come from two members of the chain, one of these contains the other, and so both pairs lie in one partial matching. So the union is a partial matching, and it contains every member of the chain.
3. *What does a maximal element give?* Here: a matching that cannot be continued, and so an injective map from $X$ to $Y$ or from $Y$ to $X$.

So of any two sets one fits into the other. In the same three steps one finds [a basis of every vector space](/read/dev.lin.bases.existence.always-a-basis). But why is the lemma true?

::drills three-steps

## Always upwards

The first idea is to climb. Take an element $x_0$. If it is not maximal, there is a larger one $x_1$, and above this perhaps $x_2$, and so on. Either one comes to a maximal element, or the chain $x_0<x_1<x_2<\cdots$ has no end. But then it has an upper bound $u$. So $u$ is maximal, one would think.

:::pause
Try this with the numbers from $0$ to $1$ and the chain $\frac12-\frac13<\frac12-\frac14<\frac12-\frac15<\cdots$ What is wrong?
+++
The chain has the upper bound $\frac12$, and $\frac12$ is not maximal. An upper bound of a chain need not be maximal: here $1$ lies above $\frac12$. Whoever has come to such a bound has to go on from there, perhaps again and again, and perhaps past infinitely many such places.
:::

So a climb may have to go on after infinitely many steps. But you have seen [how one goes on past every limit](/read/dev.set.choice.climb.four-numbers-at-most). One needs a rule that names an element of $P$ for every *subset* of $P$. With such a rule there is exactly one climb that is finished. It is a well-ordered set $W$, each element of $W$ is the one that the rule names for all before it, and the rule names for $W$ itself something that lies in $W$ already.

Last time the rule took anything that was left. Now it takes only what lies *above*. Let $c$ be a choice function for the non-empty subsets of $P$. To a subset $A$ the rule looks for elements that are larger than all elements of $A$. If there are any, it names the one that $c$ chooses among them. At the very beginning $A$ is empty. Then nothing has to be surpassed, every element of $P$ will do, and the rule names $c(P)$. With this element the climb begins. If later on nothing is larger than all of $A$, the rule names $c(P)$ once more, and this is there already.

[Each element of the climb][^up] lies above all earlier ones. So $W$ is a chain. By the assumption it has an upper bound $u$. And this $u$ is maximal: if there were some $y>u$, then $y$ would be larger than all elements of $W$. The rule would have something to choose from and would name for $W$ something new, larger than everything in $W$. But what it names for $W$ is there already.

[^up]: ![up]
  The climb in a small partial order. Above its last element there is nothing. Other elements beside it may be maximal as well.
  
  The first element is $c(P)$. An $x$ that comes later is different from it, so the rule has not had to say "there is nothing above". It has chosen $x$ among the elements above all earlier ones.

That is the whole proof. The climb can end only where nothing lies above it.

:::atom set.choice.one-function | Zorn's lemma for a set with a choice function
Let $X$ be a non-empty set, and let $c$ be a choice function on its non-empty subsets. No other form of choice is used. Let $\le$ be a partial order on $X$ in which every chain has an upper bound. Then $X$ has a maximal element.

With the axiom of choice there is such a function $c$ for every non-empty set, and this is Zorn's lemma.
:::

:::pause no
In practice one often looks at increasing *sequences* only. Is it enough if every sequence $x_0\le x_1\le x_2\le\cdots$ has an upper bound?
+++
No. Order the countable sets of real numbers by inclusion. Each sequence of them has an upper bound, its union, because countably many countable sets make only a countable set. But no countable set is maximal. The real numbers [do not fit into a list](/read/dev.set.match.missing-set.never-on-the-list), so one can always add another number.

(That the union is countable is itself paid for, with [countable choice](/read/dev.set.choice.dependent.town-without-dead-ends): for each of the sets one chooses a list.)

The climb in this order is longer than every sequence. Each of its elements is countable, and the whole of it is not bounded.
:::

::drills climb-up

## A circle

We began with choice functions, and we have got Zorn's lemma from them. From the lemma we got that two sets can always be compared. Does one lose something on this way? Perhaps the comparison of two sets is a weaker statement, and one could have it for a smaller price.

One loses nothing. [The way leads back to where it began][^circle].

[^circle]: ![circle]
  Each statement gives the next one. The arrow with the star leans on a theorem that is quoted here. The short way back from Zorn's lemma to choice does not need it.

*From comparing to well-ordering.* Suppose that of two sets one always fits into the other. Let $X$ be any set. There is a well-ordered set $W$ that does *not* fit into $X$. It is too long for $X$, so to speak. [We quote this here][^hartogs]. Its proof needs no choice. Now compare $X$ with $W$. As $W$ does not fit into $X$, the set $X$ fits into $W$. So each element of $X$ has a place in a well-ordered row, different elements have different places, and by these places $X$ itself is well-ordered.

*From well-ordering to choice.* Let a family of non-empty sets be given. Put all of them together, and take one well-ordering of their union. From each set choose the element that comes first. This is a rule for all sets at once.

From Zorn's lemma there is a shorter way back. You know everything that it needs.

:::pause
Let $(X_i)_{i\in I}$ be a family of non-empty sets. Get a choice function from Zorn's lemma, in the three steps. What do you order?
+++
Order the *partial* choices. Such a choice takes one element from each of *some* of the sets $X_i$, and none from the others. To take one from all of them, or from none, is allowed too. One lies below another if the other one chooses the same and perhaps from more sets.

1. To have chosen from no set at all is a partial choice. So the order is not empty.
2. The empty chain has the choice from no set as an upper bound. In any other chain no two members contradict each other. So all of them together are a partial choice, and it is an upper bound.
3. Take a maximal one. If a set $X_i$ were still without a choice, one could take an element of it, since it is not empty, and add it. This is *one* choice, and for one choice nobody needs an axiom. So no set is left, and the maximal partial choice is a choice from all sets.

It is the matching of the two heaps once more: what cannot be continued is finished.
:::

[^hartogs]: This is [a theorem of Friedrich Hartogs](/atom/set.size.hartogs) from 1915. The idea: collect all well-orderings of all parts of $X$, and put them in a row by their length, where equally long ones share one place. (Of two well-orderings that are not equally long, one is exactly as long as an initial part of the other. So it makes sense to call it shorter.) The row of these lengths is longer than each of the well-orderings. It was Hartogs who noticed that the comparison of any two sets gives back the axiom of choice.

:::atom set.match.comparable | That any two sets can be compared is the axiom of choice
The following two statements are equivalent, and the equivalence is proved without the axiom of choice.

(a) The axiom of choice.

(b) For any two sets $X$ and $Y$ there is an injective map $X\to Y$ or an injective map $Y\to X$.
:::

*The harmless remark about two heaps of stones, said of all sets, is the whole axiom of choice.*

:::recall guess
For any two sets it is true, if one accepts the axiom of choice. And whoever claims it for *all* pairs of sets has accepted the axiom.
:::

So there are at least four forms. They do not sound alike at all.

- *The axiom of choice.* From any family of non-empty sets one can choose.
- *Zorn's lemma.* An order in which every chain has an upper bound, and which is not empty, has a maximal element.
- *Comparison.* Of two sets one fits into the other.
- *The well-ordering theorem.* Every set can be put in a row in which every non-empty part has a first element.

Jerry Bona has said about three of them: *The axiom of choice is obviously true, the well-ordering principle obviously false, and who can tell about Zorn's lemma?* It is a joke, and it is a good one, because all three are equivalent. What one finds obvious says something about the wording.

There are many more. Two of them are near relatives of Zorn's lemma: that in a partial order every chain lies in a maximal chain, by Felix Hausdorff, and a form for families of sets that are decided by their finite parts, which is called *Tukey's lemma*. Others come from far away. Each non-empty set can be made into a group: [this too is the axiom](/read/dev.grp.order.every-set-a-group.some-operation). In [the next part](/read/dev.set.choice.spanning-tree.railway) we look for it in graphs and in spaces.

Which form should one take? Take Zorn's lemma if you look for something that cannot be made larger. Take a well-ordering if you want to treat all elements one after the other. Take a choice function if everything can be chosen at once.

::drills circle

## Everything in one line

Here is an order that you know from every morning. Socks come before shoes, trousers before shoes, and trousers before the belt. Nothing is said about the others: socks or trousers first, as you like. This is a partial order. But in the end you put on one thing after the other. So you have made a *total* order, and it contains the old one.

Do it below. Each of your decisions may settle others.

::live choice/into-line

In this game one never gets stuck. For as long as two things are not yet compared, one can decide about them, in either way. And when this is no longer possible, all things stand in one line. *The total orders are those that cannot be continued.* You have met this sentence before, with the heaps of stones in place of clothes.

So for infinitely many things one will try it in the same way. This is the last problem. But do not conclude that here is [a fifth form of the axiom][^szpilrajn].

[^szpilrajn]: That every partial order is contained in a total one was published by Edward Szpilrajn in 1930. It cannot be proved without any form of choice, and yet it does not give back the whole axiom. Both facts are quoted, and they hold if the usual axioms are free of contradictions. So not everything that one proves with Zorn's lemma is worth as much as Zorn's lemma.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Zorn's lemma in three steps: the order is not empty, each chain has an upper bound, and a maximal element is what one was looking for.
- It is proved by a climb with the rule "choose something above everything so far". The climb can end only at a chain with nothing above it.
- Upper bounds for sequences are not enough, since the climb may be longer than every sequence.
- The axiom of choice, Zorn's lemma, the well-ordering theorem and the comparison of any two sets are equivalent. Each is a statement about *all* sets or *all* orders.
- To prove the axiom of choice from a statement about all sets, look for one object from which all choices can be read off: a well-ordering of the union, or a partial choice that cannot be continued.
:::

## Problems

:::write memory proof | From memory
Prove with Zorn's lemma: for any two sets $X$ and $Y$ there is an injective map $X\to Y$ or an injective map $Y\to X$.
+++ hint
Which sets of pairs $(x,y)$ do you order, and by what?
+++ hint
For the union of a chain you have to show that nobody gets two partners.
+++
A partial matching is a set $g$ of pairs $(x,y)$ with $x\in X$ and $y\in Y$ in which no $x$ and no $y$ occurs in two different pairs. Order the partial matchings by inclusion.

The empty set is a partial matching, and so the empty chain has an upper bound too. Let a chain of partial matchings be given that is not empty, and let $g$ be its union. Two pairs of $g$ lie in two members of the chain, and one of these contains the other. So both pairs lie in one partial matching, and if they are different, they have neither $x$ nor $y$ in common. So $g$ is a partial matching, and an upper bound of the chain.

By Zorn's lemma there is a maximal partial matching $g$. Suppose that some $x\in X$ and some $y\in Y$ did not occur in it. Then $g$ together with $(x,y)$ would be a larger partial matching. So all $x\in X$ occur, and then $g$ is an injective map $X\to Y$. Or all $y\in Y$ occur, and then $g$ read backwards is an injective map $Y\to X$.
:::

In the solution of the last problem a "chain" is a chain that is not empty. The empty chain has an upper bound too: the order that is given.

::problem x.grp.order.zorn-equivalents.14
