---
id: dev.set.choice.socks-of-numbers.which-is-the-left-sock
title: What does choice make that nobody can show?
status: draft
commission: the reading "what-choice-make-nobody-can" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.socks-of-numbers.which-is-the-left-sock/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

Add every fraction to $\sqrt2$, the negative fractions too. This gives a set of numbers that we call $\sqrt2+\mathbb Q$. Do the same with $-\sqrt2$. This gives a second set, and it is the mirror image of the first: what lies to the right of $0$ in the one lies to the left of it in the other.

The two sets have no number in common. And both are everywhere. However short an interval is, it contains numbers of the first and numbers of the second.

In the same way each irrational number $x$ gives [two sets][^two], $x+\mathbb Q$ and $-x+\mathbb Q$. They are a pair, like two socks. (A set $x+\mathbb Q$ is also called a *class*.)

[^two]: If they had a number in common, we should have $x+p=-x+q$ with fractions $p,q$, and then $x=\frac{q-p}2$ would be a fraction. And if $y$ lies in one of the two sets, $y$ gives the same pair. So each irrational number belongs to exactly one pair.

:::write guess line | The left sock
Give a rule that says for *each* of these pairs which of the two is the left sock. If you find none, say what you have tried.
:::

## Left and right

With one pair there is no difficulty. Let the left one be the set that contains $\sqrt2$. But what about the pair of $2\sqrt2$, and the pair of $3\sqrt2$? These are new pairs, for the sums and the differences of $\sqrt2$, $2\sqrt2$ and $3\sqrt2$ are multiples of $\sqrt2$, and none of them is a fraction except $0$. A rule must say it for all pairs at once.

:::pause
*The left sock is the one that belongs to the positive one of the numbers $x$ and $-x$.* What is wrong with this rule?
+++
It depends on the number with which one begins, and not only on the pair. The numbers $\sqrt2$ and $\sqrt2-3$ lie in the same set. The first is positive and would make this set the left one. The second is negative. Its mirror image $3-\sqrt2$ is positive, lies in the other set and would make the other one the left sock.

Each of the two sets contains positive and negative numbers.
:::

One thing we know already. [At the round table](/read/dev.set.choice.fair-rule.rock-paper-scissors) no rule could name a winner, because a turn left the picture as it was and nobody in place. Here *the mirror* does the same. It carries every pair to itself and exchanges its two socks. So a rule that treats left and right alike has no chance, not even for a single pair. (Whoever says "the set that contains $\sqrt2$" does not treat them alike, for the mirror makes $-\sqrt2$ of $\sqrt2$.) But our line has a left and a right, and a rule may use them. Is this enough?

Let us try it with larger steps. Add to $x$ not all fractions, but only the *integers*. The set $x+\mathbb Z$ also has its mirror image $-x+\mathbb Z$. But now there is a rule. Neighbouring numbers of the set have the distance $1$. So there is a first one to the right of $0$, and in the mirror image too. Of the two sets take the one that [comes first][^first]. For irrational $x$ they never come at the same time.

[^first]: ![first]
  The set $x+\mathbb Z$ has one number $r$ between $0$ and $1$, and its mirror image has the number $1-r$ there. The left sock is the one whose number is smaller than $\frac12$. The number $\frac12$ itself does not occur, since $x$ is irrational.

The same works with half steps, with thirds, and with the steps $\frac1n$ for every $n$. So let the steps become finer and finer. Every fraction is a multiple of some step $\frac1n$, and so all steps together give all fractions. Look at what becomes of the left sock, for $n=1,2,3,\dots$ and then for $n=1,2,4,8,\dots$

::live choice/left-sock

It changes its mind, and it does not stop. *For every irrational $x$ the one set is first for infinitely many $n$, and the other one is first for infinitely many $n$ as well.*

With $n=1,2,4,8,\dots$ you can see why. The set that leads has its first number in the first half of a step. Now cut all steps into halves. As long as the same set leads, its first number stays where it is, and the step is only half as long. So its *share* of the step has doubled. This cannot go on for long, since the leader has less than one half. Every lead is used up by doubling. To write this down is the first problem at the end.

And with all fractions at once there is no first number to the right of $0$. Both sets come as near to $0$ as you like. So nothing remains of the rule.

One can go on trying for a long time. In fact we can *prove* that every attempt must lead to something very strange. For this we ask what the set of all left socks looks like.

::drills rules

## The set of all left socks

Suppose that from each pair one set has been chosen, by a rule or without one. Put all the numbers of the chosen sets together, and call this set $A$. Every irrational number lies in $A$ or in the mirror image $-A$, and none lies in both. And *$A$ does not change if one moves it by a fraction.* For each of the chosen sets goes over into itself.

Suppose for the moment that one can ask this question: how much of the interval from $0$ to $1$ belongs to $A$?

:::pause
Think of it as a share. What does symmetry say?
+++
The mirror image has in the interval from $-1$ to $0$ the same share as $A$ has from $0$ to $1$. Now move the mirror image by $1$. It does not change, but the interval from $-1$ to $0$ becomes the interval from $0$ to $1$. So in this interval $-A$ has the same share as $A$. Together they have everything except the fractions, and these [have the length $0$](/read/dev.ana.length.dust.half-a-stick). So each has the share one half.

The same holds for every interval from $a$ to $b$ whose ends are fractions. The mirror carries it to the interval from $-b$ to $-a$, and a shift by $a+b$ brings it back. An interval with other ends contains such intervals that fill it up to as little as one likes. So in *every* interval each of the two has the share one half.
:::

So if $A$ has a length, it fills exactly one half of each interval, of each long one and of each short one. This is no set that one can draw. Take any set made of intervals. Where there is an interval, it has the whole, and where there is a gap, it has nothing. Nowhere does it have one half of *everything* however closely one looks.

The same is true for all sets that have a length at all. Analysis gives a length to the intervals and to all sets that one can make from them with complements and countable unions, and also to every set that differs from one of these only inside a set of length $0$. For sets with a length we [borrow a theorem][^crowded], which we do not prove here. It says: *if a set has a length and this is not $0$, then there is some interval of which the set fills more than three quarters.* Coarsely speaking, one comes near to such a set by intervals, and one of these must be nearly full.

[^crowded]: It is the theorem that [a set of positive measure almost fills some interval](/atom/ana.measure.crowded). There it is said of Borel sets, and every measurable set contains a Borel set of the same length. "To have a length" means here: to be *Lebesgue measurable*.

So let us suppose that $A$ has a length.

- It is not $0$. Otherwise the mirror image would have the length $0$ too, and the fractions have the length $0$ as well. But these three together are the whole line.
- So there is an interval $I$ of which $A$ fills more than three quarters.
- Then $-A$ fills more than three quarters of the mirrored interval $-I$.
- Move $-I$ by a fraction until it [lies nearly on][^over] $I$. The set $-A$ does not change by this. So $-A$ also fills more than one half of $I$.
- But $A$ and $-A$ have no number in common. They cannot both have more than one half of $I$.

[^over]: ![over]
  Above $A$ in the interval $I$, and below it $-A$ in the mirrored interval, moved over it. One can choose the fraction so that the shift misses less than an eighth of the length. Then $-A$ still has more than $\frac34-\frac18=\frac58$ of $I$.

So $A$ has no length. Whoever tells left socks from right ones, in whatever way, has made a set without a length.

:::atom set.choice.socks-of-numbers | Socks made of real numbers
For a real number $x$ let $x+\mathbb Q$ be the set of all numbers $x+q$ with rational $q$. If $x$ is irrational, the two sets $x+\mathbb Q$ and $-x+\mathbb Q$ are different, and each is the mirror image of the other. Call them a *pair*.

(a) The axiom of choice, even only for families of sets with two elements, gives a set $A$ of real numbers that is a union of such classes and contains exactly one class from each pair.

(b) No such set $A$ is Lebesgue measurable, that is, no such $A$ differs from a Borel set only by a subset of a Borel set of length $0$.
:::

::drills halves

## Could one not give it a length?

Perhaps the fault lies with the notion of length. Somebody might find a better one that gives a length to *all* sets. What should it do? The interval from $0$ to $1$ has the length $1$. Moving a set does not change its length. And if a set is cut into countably many pieces, their lengths add up. More we do not ask.

Giuseppe Vitali showed in 1905 that even this is too much. He chose not between two sets, but *one number from each set $x+\mathbb Q$*. This is again a use of the axiom of choice. Such a number can be taken from $0$ up to but not including $1$, for every set $x+\mathbb Q$ comes into this interval. Let $V$ be the set of the chosen numbers.

Now move $V$ by all fractions $q$ between $-1$ and $1$. The sets $V+q$ have no number in common, because $V$ contains only one number of each class. They all have the same length as $V$. Together they cover the interval from $0$ up to but not including $1$. And they all lie between $-1$ and $2$.

:::pause
How long is $V$?
+++
Infinitely many equal lengths are to have a sum that is at least $1$ and at most $3$. If the length of $V$ is $0$, the sum is $0$. If it is larger than $0$, however little, the sum is infinite. So no number is possible.
:::

:::atom set.size.vitali | Not every set has a length
There is no function $\lambda$ that assigns to every subset of $\mathbb R$ a number in $[0,\infty]$ and has these three properties.

(a) $\lambda([0,1))=1$.

(b) $\lambda(A+t)=\lambda(A)$ for all $A\subseteq\mathbb R$ and $t\in\mathbb R$, where $A+t$ is the set of all $a+t$ with $a\in A$.

(c) $\lambda(A_0\cup A_1\cup\cdots)=\lambda(A_0)+\lambda(A_1)+\cdots$ for all disjoint sets $A_0,A_1,\ldots$
:::

In analysis one draws a modest conclusion. One keeps the three properties and gives a length to some sets only, the measurable ones. Nearly all sets that one meets there are of this kind.

In space something still stranger happens. There one can cut a ball into *finitely many* pieces, move these, and put them together to two balls, each as large as the first one. This is a theorem of Stefan Banach and Alfred Tarski from 1924, and we do not prove it here. The pieces are made with choices of this kind, and they cannot all have a volume. Otherwise the volumes of the pieces would add up to one ball and also to two.

## Three things that are not the same

We have a set of left socks only from a choice, and no rule for it. What exactly does this mean? Three statements are easily mixed up.

1. *We know no rule.* This is a report about what people have found. Such a report alone could change tomorrow. And it depends on what one is given. Whoever is given a [well-ordering](/read/dev.set.choice.climb.four-numbers-at-most) of the real numbers has a rule: from each pair take the set that contains the first number of both together.
2. *No rule gives a set that has a length.* This we have proved. So no rule that is built from intervals by complements and countable unions will do. This will not change.
3. *Without an axiom of choice one cannot prove that there is such a set.* This is a statement about axioms, and it is much harder. We quote it.

The third one goes back to [Robert Solovay][^solovay]. He showed: even with dependent choice, which is enough for nearly all of analysis, the usual axioms do not prove that there is a set without a length.

[^solovay]: His theorem appeared in 1970. He assumes that a certain stronger list of axioms is free of contradictions. So under this assumption one cannot prove with dependent choice that there is a choice from all our pairs. He also showed, under the same assumption: there is a world of sets in which the axiom of choice holds and in which every set of real numbers that is defined by a formula, without any further data, has a length. So of no such formula can one prove, even with the axiom of choice, that it defines a set of left socks.

  For our socks one can even do without the stronger list. Saharon Shelah showed in 1984: if the usual axioms are free of contradictions, then with dependent choice they do not prove that there is a set without the *property of Baire*. This is a cousin of having a length. Call a set *meagre* if it is a union of countably many sets each of which is dense in no interval. A set has the property of Baire if it differs from some open set only by a meagre set.

  A set $A$ of left socks never has this property. If $A$ were meagre, $-A$ would be meagre too, and with the fractions the whole line. This contradicts [Baire's theorem](/read/dev.set.choice.spanning-tree.railway). So if $A$ had the property, the open set would contain an interval, and in this interval only a meagre part would be missing from $A$. Shifts by fractions do not change $A$, and countably many shifts of the interval cover the line. So on the whole line only a meagre set would be missing from $A$, and the same would hold for $-A$. But what is missing from $A$ contains $-A$, and so again the whole line would be meagre.

:::pause yes
Does it follow, under Solovay's assumption, that one cannot prove with dependent choice alone that there is a choice from every family of sets with two elements?
+++
Yes. Otherwise one could prove that there is a choice from the pairs of sets $x+\mathbb Q$ and $-x+\mathbb Q$, and the left socks would be a set without a length.

So to choose between *two* things, infinitely often, can already be more than dependent choice can pay for. What makes it hard is not how large each set is from which one chooses. It is that the pairs cannot be put in a list, and that the two things in a pair look alike.
:::

:::recall guess
Whatever you have written, if it is a rule that works for all pairs, it describes a set without a length. If it makes this set out of intervals, with complements and countable unions only, it must fail somewhere. Can you now say where yours fails? Try it on $\sqrt2$ and on $\sqrt2-3$, which lie in the same sock.
:::

So this is what one buys with the axiom of choice: things that *are there*, and the axiom does not say which they are. Some people have rejected the axiom for this reason. Most keep it, since it makes so many theorems simple. But one should know which of the things one speaks of are of this kind. In [the next story](/read/dev.set.choice.prediction.lamp-without-a-law) such a thing even seems to look into the future.

::drills kinds

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A rule for pairs must depend on the pair only, and not on the element with which one happened to begin.
- Each irrational $x$ gives a pair of sets, $x+\mathbb Q$ and $-x+\mathbb Q$. Whoever chooses one from each pair has made a set without a length.
- The reason is symmetry. The set and its mirror image would both fill one half of every interval, and a set that has a length fills some interval almost completely, or its length is $0$.
- With the axiom of choice there is no notion of length for *all* sets of real numbers that is unchanged by shifts, adds up over countably many pieces and gives the unit interval the length $1$.
- "We know no rule", "no rule gives something measurable" and "it cannot be proved without an axiom" are three different statements.
:::

## Problems

:::write changes-mind proof | The left sock changes its mind
Let $x$ be irrational. For each $n\ge1$ the numbers $x+\frac kn$ with integers $k$ have a first one to the right of $0$, and so have the numbers $-x+\frac kn$. Show that for infinitely many $n$ the first comes before the second. (Then the other case follows too. Why?)
+++ hint
Let $r_n$ be the first number of $x+\frac1n\mathbb Z$ to the right of $0$. Then $\frac1n-r_n$ is the first one of the mirror image. Look at $y_n=nr_n$. When does the first come before the second?
+++ hint
Suppose that from some $n$ on always $y_n>\frac12$. Look at $1-y_n$ and then at $2n,4n,8n,\dots$
+++
Let $r_n$ be the first number to the right of $0$ of the form $x+\frac kn$. Then $0<r_n<\frac1n$, since $x$ is irrational, and the numbers $-x+\frac kn$ have $\frac1n-r_n$ as their first one. Let $y_n=nr_n$, so $0<y_n<1$. Then $y_n-nx$ is an integer, and the first set comes before the second exactly if $y_n<\frac12$. Never is $y_n=\frac12$.

Suppose that this holds for finitely many $n$ only. Then there is some $n$ such that $y_m>\frac12$ for all $m\ge n$. Let $z_m=1-y_m$, so $0<z_m<\frac12$ for $m\ge n$. Since $z_m+mx$ is an integer, $z_{2m}-2z_m$ is an integer too. But both $z_{2m}$ and $2z_m$ lie between $0$ and $1$. So $z_{2m}=2z_m$. Hence $z_{2n}=2z_n$, $z_{4n}=4z_n$, $z_{8n}=8z_n$, and so on. At some time such a number is larger than $\frac12$. This is a contradiction.

For the other case put $-x$ in place of $x$. Then the two sets exchange their parts.
:::

In the last problem switches take the place of numbers, and coins the place of length. For part (b) you need from the theory of chance what an event is and that a fair coin is fair. The solution of this part uses a theorem on chances, to which it gives a link.

::problem x.set.choice.infinite-switch
