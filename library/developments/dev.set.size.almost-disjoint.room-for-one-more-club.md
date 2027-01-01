---
id: dev.set.size.almost-disjoint.room-for-one-more-club
title: How many infinite sets of natural numbers can have almost nothing in common?
status: draft
commission: the reading "how-much-room-in-list" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.size.almost-disjoint.room-for-one-more-club/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

People found clubs. The members of a club are natural numbers, and each club has infinitely many of them. There is one law: *any two clubs may have only finitely many members in common.*

If the first two clubs are the even numbers and the odd numbers, no third club can be founded. A third one would have infinitely many members. So it would have infinitely many even ones or infinitely many odd ones, and this is forbidden.

So with two clubs everything can be full. Now be more careful. Let each prime number $p$ have a club, with the members $p,p^2,p^3,\dots$ These are endlessly many clubs, and no two of them share anything.

:::pause yes
Can one more club join them?
+++
Yes, the club of the prime numbers $2,3,5,7,\dots$ themselves. It takes *one* member from each of the others, and that is allowed.

This was no lucky case. Two clubs can be full, but if the clubs form an endless list, there is always room for one more. The last problem shows it.
:::

Even if one more joins them, they are still no more than a list. Does this go on for ever?

:::write guess line | More than a list?
Take as many clubs as you can, all at once, so that any two obey the law. Do they always fit into a list, as the numbers $0,1,2,\dots$ do? Or can there be more? Say what you believe.
:::

## With a bound there is a list

Let us first make the law stricter: *no* common members at all, as with the powers of the primes. Then there cannot be more clubs than fit [into a list](/read/dev.set.match.next-fraction.no-fraction-twice). For every club has a smallest member, and different clubs have different ones. So clubs can be called by numbers.

Now allow *one* common member.

:::pause no
Can there now be more clubs than fit into a list?
+++
No. Look at the *two* smallest members of each club. If two clubs had the same two, they would have two common members. So different clubs have different pairs. The pairs of numbers fit into a list, and with them the clubs.
:::

In the same way it goes with two common members, or with a hundred. If any two clubs have at most $n$ members in common, a club is known from its $n+1$ smallest members, and [finite sets of numbers fit into a list](/read/dev.set.match.next-fraction.no-fraction-twice). *As long as there is a bound, there is a list.*

But the law gives no bound. It says that the common members of any two clubs are finitely many. For one pair there may be $3$, for another a million. One would think that this makes little difference.

::drills bounds

## Double, or double and add one

Here is a way to found clubs. Every club begins with the member $1$. After the member $n$ comes $2n$ or $2n+1$, and the club may decide each time anew. Two examples are
$$1,2,4,8,16,\dots\quad\text{and}\quad1,3,6,13,26,\dots$$
Press a number in the tree, and the club that is switched on is led through it.

::live set-size/two-clubs

The members are the places where a branch of this tree passes. Every positive integer stands in the tree exactly once. For every one except $1$ has only one possible predecessor, [half of it, rounded down][^before], and this is a smaller positive integer. So the way back is always the same, and it ends at $1$. If two clubs have a common member $m>1$, they also have the same predecessor of $m$, and the same one before that, back to $1$. Hence *two clubs agree at the beginning, and once they have parted, they never meet again.*

[^before]: For $13$ this is $6$, then $3$, then $1$. If one writes the numbers with the digits $0$ and $1$ only, in base two, one takes away the last digit: $13$ is $1101$, and then come $110$, $11$, $1$. So the members of a club are the beginnings of one endless row of digits.

So all these clubs obey the law. And how many are there? Each is an endless row of decisions between two possibilities, and different rows give different clubs. These are the endless rows of zeros and ones, and we have seen that [there are as many of these as real numbers](/read/dev.set.size.continuum.weaving-two-decimals). *So there are as many clubs as real numbers.*

:::atom set.size.almost-disjoint | Many sets of numbers that hardly meet
There is a set $\mathcal A$ of infinite subsets of $\mathbb N$ that has the size of $\mathbb R$, such that $A\cap B$ is finite for any two different $A,B\in\mathcal A$.
:::

More is not possible, since $\mathbb N$ has only as many subsets as there are real numbers.

:::recall guess
They need not fit into a list. There can be as many clubs as real numbers, all of them in the one small set $\mathbb N$.
:::

:::pause
How does this agree with what we found about bounds?
+++
Two of these clubs can have as many common members as you like, if they part late. So there is no bound for all pairs together. If you allow only clubs of which any two part within the first ten steps, there are at most $2^{10}$ of them.
:::

::drills branches

## Numbers that approach a number

Here is quite another proof. Which countably infinite set the members are taken from does not matter, since all of them are matched with $\mathbb N$. So let us take the fractions.

Found a club for *every real number* $x$. Its members are [endlessly many fractions that approach $x$][^approach]: choose one fraction after the other, always a new one, the $n$-th one closer to $x$ than $\frac1n$. If two clubs, for $x$ and for $y$, had infinitely many common members, these would approach $x$ and also approach $y$. But [a sequence has only one limit](/read/dev.ana.near.limits.distances-alone). So $x=y$.

In other words, the clubs of two different numbers have only finitely many common members. In particular they are two different clubs. So again there are as many clubs as real numbers.

[^approach]: ![approach]
  Two real numbers and some members of their clubs. Around $x$ and around $y$ there are intervals that do not meet. All members of the first club except finitely many lie in the one, and all of the second club except finitely many in the other.

::proofs two-ways

The two proofs are near relatives. Cut off a row of binary digits after $1,2,3,\dots$ places, and you get fractions that approach a number. But each proof has something of its own. The first needs [no choice][^choice], and it says exactly which members two clubs have in common. The second does not need digits. It works in the plane and in space as well, if one takes the points with rational coordinates in place of the fractions. They fit into a list, infinitely many of them lie in every disc or ball, and no sequence has two limits.

[^choice]: In the second one, a fraction has to be chosen again and again. But here, too, a rule can choose: put the fractions into a list, and always take the first one that will do.

## Each inside the next

Now a law of the opposite kind. *Of any two clubs, one must contain the other.* So the clubs form a chain, and of two different clubs the one has all the members of the other and some more.

> *A proof that such a chain fits into a list.* Every club, except perhaps the largest, is contained in larger ones. So the next one has a member that it lacks. Assign to each club such a new number. Different clubs get different numbers. So there are not more clubs than numbers.

:::pause no
Is this proof correct?
+++
No. It speaks of the *next* club, and there need not be one. Between a club and any larger one there may always be a further one, as there is always a fraction between two others. Such a chain follows at once. But suppose that every club except the largest has a next one. Then the proof can be saved. Give to each club the smallest number that its next club has and that it lacks itself. If $A$ lies inside a different club $B$, the next club after $A$ lies in $B$ or is $B$. So the number of $A$ belongs to $B$, and the number of $B$ does not. Hence they are different. If there is a largest club, it gets no number, and one more club does not matter.
:::

And the assertion is wrong too. Let again the members be fractions. For every real number $x$ let [all fractions below $x$][^cut] form a club. If $x<y$, the club of $x$ lies inside the club of $y$, and it is a different one, since there is a fraction between $x$ and $y$. (These are the sets by which [a number is known from answers](/read/dev.set.size.continuum.weaving-two-decimals): its members are the fractions $q$ for which "Is $q<x$?" is answered with yes.) So there is a chain with as many clubs as real numbers.

[^cut]: ![cut]
  Two clubs of the chain. The larger one contains everything in the smaller one, and between the two there is one club for every number between $x$ and $y$.

It is a strange picture. Only countably many members are there, and the clubs grow through uncountably many stages. If every stage had a next one, this would be impossible.

::drills chains

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Take a family of infinite sets of natural numbers. If any two of them have at most $n$ common members, for one fixed $n$, the family fits into a list. Look at the $n+1$ smallest members.
- If any two have only finitely many common members, without a bound, there can be as many infinite sets as real numbers: the branches of a tree, or fractions that approach a number.
- For a question about countable sets, choose the countable set that has the best shape: words, a tree, or the fractions.
- A chain of sets of numbers can also be as large as the line. The word "next" has to be earned.
:::

## Problems

:::write memory proof | From memory
Prove that there are as many infinite subsets of $\mathbb N$ as real numbers, any two of which have only finitely many common elements. Say why yours are as many.
+++ hint
You may replace $\mathbb N$ by any other countably infinite set, for example by the finite words in $0$ and $1$.
+++
Let $W$ be the set of all finite words in $0$ and $1$. It is countably infinite. For an endless row $s=(s_1,s_2,\dots)$ of zeros and ones let $A_s\subseteq W$ consist of the words $s_1s_2\dots s_n$ with $n\ge1$. There is one for each $n$, so $A_s$ is infinite.

Let $s\neq t$, and let $k$ be the first place at which they differ. If a word of length $n$ lies in $A_s$ and in $A_t$, then $s$ and $t$ agree in the first $n$ places, so $n<k$. Hence $A_s$ and $A_t$ have exactly $k-1$ common words. In particular they are different, since they are infinite. So the sets $A_s$ are as many as the rows $s$, and these are as many as the real numbers.

A bijection from $W$ to $\mathbb N$ carries the sets $A_s$ to infinite subsets of $\mathbb N$, and the common elements to common elements.
:::

:::note
![strips]
For the problem on the streets in a town: the points with integer coordinates near two lines, each in its own colour. The largest dots, where the two strips cross, are near both.
:::

:::write strips proof | Streets in a town
The points of the plane with integer coordinates are the houses of a town. For each real number $m$ let the club of $m$ consist of all houses whose distance from the line $y=mx$ is less than $1$. Show that each club has infinitely many members, and that the clubs of two different numbers have only finitely many in common. So this is a third proof.
+++ hint
Go along the line, and look for a house near each point with a whole number $x$.
+++ hint
What is the shape of the set of all points that are near both lines?
+++
For each integer $x$ let $y$ be the integer $\lfloor mx\rfloor$. Then the house $(x,y)$ lies below the point $(x,mx)$ of the line or on it, by less than $1$. So its distance from the line is less than $1$. There is such a house for each $x$, so the club is infinite.

Let $m\neq m'$. The points at a distance of less than $1$ from the first line form a strip, and those near the second line form another. The two lines are not parallel, so the strips have a parallelogram in common. This is bounded, and it contains only finitely many points with integer coordinates.

There is one club for each real number, and different numbers have different clubs, since two equal clubs would have infinitely many common members.
:::

In the last part of the next problem ask first whether $\mathcal C$ can be countable. For this part you may use a fact without proof: every set of clubs that obey the law is contained in one to which no club can be added. It follows from *Zorn's lemma*, a form of the axiom of choice.

::problem x.set.match.one-more-club
