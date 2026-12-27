---
id: dev.ana.length.dust.half-a-stick
title: What is length for a complicated set?
status: draft
commission: the reading "what-length-for-complicated-set" of the inquiry "measure" in docs/proposals/levels, written in the lane "c2" of issue 1645
checks: dev.ana.length.dust.half-a-stick/checks/
mathematics: dev.ana.length.dust.half-a-stick/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a stick of length $1$ and cut a piece of length $\frac14$ out of its middle. Two sticks remain. Out of the middle of each cut a piece of length $\frac1{16}$. Out of the middle of each of the four sticks that now remain cut $\frac1{64}$. [Go on for ever.][^dust]

[^dust]: ![dust]
  The stick after $0$, $1$, $2$, $3$ and $4$ steps. The pieces cut out do not take their ends with them, so the ends of every stick stay for ever.

All pieces cut out have together the length

$$\begin{aligned}&\frac14 + \frac2{16} + \frac4{64} + \cdots \\ &\quad= \frac14 + \frac18 + \frac1{16} + \cdots = \frac12 .\end{aligned}$$

What is left at the very end is a kind of dust. No two grains of it hang together: after $n \ge 1$ steps each stick is shorter than $\frac1{2^n}$, so between any two grains there is a cut at some time. No interval of positive length has survived, however short. And still, half of the stick was never cut out.

:::write guess line
So how long is the dust? Is it $\frac12$, because this is what the cuts have left? Or is it $0$, because there is no piece in it that one could measure? Say what you believe, and why.
:::

The question sounds as if one only had to look. But what are we looking for? We know the length of an interval, $b - a$. We know what the length of two or three separate intervals is. For a set like the dust nobody has told us what the word means. We have to choose, and the choice has to be good enough that parts add up to the whole.

## The cheapest cover

Here is a way to ask for the size of any set, however wild it is. Buy intervals and cover the set with them. An interval costs its length. What is the cheapest price?

One cannot always pay the cheapest price itself, but only come as close to it as one likes. So we mean the largest number that no cover can undercut. And how many intervals may one buy? Finitely many, of course. Or is this not so clear?

Let us try it. Call the price with finitely many intervals $c(A)$. The dust lies in the $2^n$ sticks that remain after $n$ steps. They cost less and less, and the price goes down to $\frac12$. That is what we hoped for. And the part that was cut out?

:::pause
All the cuts together make up a set $U$. Every interval of positive length inside the stick, however short, has points in common with $U$. Cover $U$ with finitely many intervals. What do they cost at least?
+++
They cost at least $1$. Add to each interval its two ends, which costs nothing. Now look at a point of $[0, 1]$ that is still uncovered. Finitely many closed intervals leave some space around it. But in every such space there are points of $U$, and these should be covered. So no point is uncovered. Finitely many intervals that cover $[0, 1]$ cost at least $1$.
:::

The cuts have the price $1$, and the dust has at least $\frac12$. (We shall see that no cover of the dust is cheaper.) Together they are the stick, and it costs $1$. So one half and one make one. This price is useless as a length.

What went wrong? The cuts are intervals themselves. The most natural way of covering them is to buy each cut, for $\frac14 + \frac18 + \cdots = \frac12$. But these are infinitely many.

::live ana-length/price

:::atom ana.lebesgue.existence | The price of a set
For a set $A$ of real numbers let $\lambda^*(A)$ be the greatest number that is not larger than any sum

$$|I_1| + |I_2| + |I_3| + \cdots ,$$

where $I_1, I_2, I_3, \dots$ is a finite or endless sequence of bounded intervals that together cover $A$, and $|I|$ is the length of $I$. If each such sum is infinite, $\lambda^*(A) = \infty$. This number is called the *outer length* of $A$.
:::

:::aloud
$\lambda^*(A)$ | the outer length of A, or: lambda star of A
:::

A sequence, but not more. If one could buy an interval for each point, [every set][^points] would be free, for a single point costs nothing.

[^points]: The interval $[x, x]$ has the length $0$. In the [plane or in space](/atom/ana.lebesgue.existence) one covers with boxes, and a box costs its area or its volume. Everything on this page goes in the same way there.

## Is everything free now?

A new danger appears at once. With sequences one can cover more cheaply. Perhaps much too cheaply?

:::pause
What is the outer length of the set of all fractions between $0$ and $1$? Remember the [umbrellas][^umbrellas].
+++
It is $0$. Write the fractions in a list. Cover the first with an interval of length $\frac\varepsilon2$, the second with one of length $\frac\varepsilon4$, the third with $\frac\varepsilon8$, and so on. Together this costs $\varepsilon$, and $\varepsilon$ is as small as we like.
:::

[^umbrellas]: ![umbrellas]
  Over each fraction an umbrella, each half as wide as the one before (the picture is not to scale). [In how many ways can one say that the line has no gaps?](/read/dev.ana.line.equivalent-forms.six-promises)

The fractions lie everywhere, and they cost nothing. With finitely many intervals they cost as much as the whole stick. The same trick makes *every* set free that can be written in a list. More than that: if $A_1, A_2, \dots$ are any sets, one can cover $A_n$ at a price of at most $\lambda^*(A_n) + \frac\varepsilon{2^n}$ and put all covers together. So

$$\begin{aligned}&\lambda^*(A_1 \cup A_2 \cup \cdots) \\ &\quad\le \lambda^*(A_1) + \lambda^*(A_2) + \cdots\end{aligned} \tag{1}$$

The whole never costs more than its parts. This was easy. But now one has to worry about the stick itself. Could somebody cover $[0, 1]$ with a very clever sequence that costs only one half? Then everything would fall apart.

Nobody can. This is the only place where something must be known about the line, and [we know it][^promise]: open intervals that cover $[a, b]$ have together a length of more than $b - a$. If the intervals of a cover are not open, make the $n$-th one longer by $\frac\varepsilon{2^n}$ and open. This costs at most $\varepsilon$ more. So every cover costs at least $b - a$, and

$$\lambda^*([a, b]) = b - a .$$

[^promise]: If open intervals cover $[a, b]$, finitely many of them are enough, and then one can count from the right end to the left. [The proof](/read/dev.ana.line.equivalent-forms.six-promises)

It remains the same without the ends, for these are free. So an interval has its old length, and we have lost nothing.

::drills cheap

## To cut without loss

Now to the adding. For two sets without common points we want $\lambda^*(A \cup B) = \lambda^*(A) + \lambda^*(B)$. By (1) the left side is not larger. Can it be smaller?

It could be smaller if $A$ and $B$ were so entangled that intervals bought for the one always cover much of the other too. With finitely many intervals the dust and the cuts were entangled in this way. We do not know yet whether it can happen with sequences. So let us not claim that it never happens. Let us look for sets that *cut well*.

:::pause
Let $H$ be a half line, all numbers smaller than $c$. Take any set $T$ at all, however wild. Does $H$ cut $T$ into two parts whose prices add up to the price of $T$?
+++
Yes. Take any cover of $T$. [Cut every interval at $c$.][^half] The left pieces cover the part of $T$ in $H$, the right pieces cover the rest. And the two pieces of an interval have together its length. So the two parts of $T$ together do not cost more than this cover. This is true for every cover of $T$, so they do not cost more than $T$. By (1) they do not cost less.
:::

[^half]: ![half]
  Each interval of the cover is cut at $c$. No length is lost and none is added.

The half line cuts everything well, for it cuts every interval well. This is worth a name. It is not enough to ask that $A$ cuts the stick well. After one cut we want to cut the pieces again, by another set, and the pieces may look like anything. So we ask it for all $T$.

:::atom ana.lebesgue.caratheodory | Sets that cut well
Call a set $A$ *measurable* if for every set $T$

$$\lambda^*(T) = \lambda^*(T \cap A) + \lambda^*(T \setminus A) .$$

If $A$ is measurable, so is its complement. If $A_1, A_2, A_3, \dots$ are measurable, so is their union, and if no two of them have a common point,

$$\begin{aligned}&\lambda^*(A_1 \cup A_2 \cup \cdots) \\ &\quad= \lambda^*(A_1) + \lambda^*(A_2) + \cdots .\end{aligned}$$

Every set of outer length $0$ is measurable.
:::

:::aloud
$\lambda^*(T \cap A)$ | the outer length of what T and A have in common
$T \setminus A$ | T without A
:::

*Proof.* Only one half has to be shown: the parts of $T$ together do not cost more than $T$. The other half is (1). The complement is clear, because the condition says the same about both sides of a cut.

*Two sets.* Let $A$ and $B$ cut well. Take $T$ and cut it by $A$. Then cut what is outside $A$ [once more, by $B$][^cuts]. No cut loses anything, so the three pieces add up to $T$. The first two pieces together are the part of $T$ in $A \cup B$. By (1) this part costs at most as much as the two pieces. So $A \cup B$ cuts well.

[^cuts]: ![cuts]
  The set $T$, first cut by $A$, then the rest by $B$. The two pieces on the left make up the part of $T$ in $A \cup B$.

*A sequence without common points.* Cut $T$ by $A_1$, the rest by $A_2$, the new rest by $A_3$, and so on. After $n$ cuts

$$\begin{aligned}\lambda^*(T) = {}&\lambda^*(T \cap A_1) + \cdots \\ &+ \lambda^*(T \cap A_n) + \lambda^*(\text{the rest}) .\end{aligned}$$

The rest still contains everything of $T$ that lies in none of the sets. So it costs at least $\lambda^*(T \setminus A)$, where $A$ is the union of all. This is true for every $n$, and this bound does not depend on $n$. Hence

$$\begin{aligned}\lambda^*(T) \ge {}&\lambda^*(T \cap A_1) + \lambda^*(T \cap A_2) \\ &+ \cdots + \lambda^*(T \setminus A) .\end{aligned}$$

By (1) the endless sum is at least $\lambda^*(T \cap A)$. So $A$ cuts well. Now choose $T = A$. Nothing lies outside, and we read that the parts of $A$ add up to at most $\lambda^*(A)$. With (1) they add up to it exactly.

*Any sequence.* From $A_2$ take away what lies in $A_1$, from $A_3$ what lies in $A_1$ or $A_2$, and so on. The new sets cut well by what we know about two sets and complements. They have no common points, and they have the same union.

*Outer length zero.* If $\lambda^*(A) = 0$, then $T \cap A$ is free, and $T \setminus A$ does not cost more than $T$. $\blacksquare$

:::pause
Where did the proof use that a cover may be a sequence, and not only finitely many intervals?
+++
Only in (1), and there only for infinitely many sets. For finitely many sets $c$ satisfies (1) too. So finite unions would work as well with $c$. What breaks is the step to a sequence: the fractions are a sequence of points, each point is free, and $c$ of all of them together is $1$.
:::

Which sets cut well? Half lines do. So do intervals, for an interval is what one half line leaves of another, or a point more or less. An open set is a [union of countably many intervals][^open]. So open sets cut well, and closed sets, their complements. Whatever one can get from intervals by complements and by unions of sequences, in as many rounds as one likes, cuts well. For these sets we now say *length*, and write $\lambda$ instead of $\lambda^*$.

[^open]: Around each point $x$ of an open set there is an interval with fractions as ends that contains $x$ and lies in the set. There are only countably many such intervals.

::drills cuts

## The dust is weighed

The dust $F$ is what the cuts leave of $[0, 1]$. The cuts are open intervals without common points, so they have together the length $\frac12$. Everything cuts well. So

$$\lambda(F) = 1 - \frac12 = \frac12 .$$

:::recall guess
The dust has the length $\frac12$. It contains no interval of positive length, and still every sequence of intervals that covers it costs at least $\frac12$. Length does not ask how a set hangs together.
:::

There is another way to see it, and it says more. After $n$ steps there is a set $F_n$ of $2^n$ sticks. These sets become smaller and smaller, and the dust is what they have in common. Is its length the limit of theirs?

:::atom ana.measure.continuity | Limits of sets
Let $A_1, A_2, \dots$ be measurable.

If each set lies in the next one, the length of the union is the limit of $\lambda(A_n)$.

If each set contains the next one, and $\lambda(A_1)$ is finite, the length of what all of them have in common is the limit of $\lambda(A_n)$.
:::

:::pause
The union of growing sets consists of $A_1$ and what each new set adds. Finish the first part, and get the second one from it. Why must $\lambda(A_1)$ be finite?
+++
The sets $A_1$, $A_2 \setminus A_1$, $A_3 \setminus A_2$ and so on have no common points. Their lengths add up to the length of the union, and the first $n$ of them add up to $\lambda(A_n)$. For shrinking sets look at what has been lost: $A_1 \setminus A_n$ grows, to everything in $A_1$ that is lost at some time. Subtract from $\lambda(A_1)$. This is only possible if it is finite. The half lines $[n, \infty)$ have nothing in common, and each has infinite length.
:::

After $n$ steps the $2^n$ sticks have together the length $1 - \frac14 - \cdots - \frac1{2^{n+1}} = \frac12 + \frac1{2^{n+1}}$, and the limit is $\frac12$.

Now take one stick $J$ of those that remain after $n$ steps. All of them are treated alike from here on. So each contains the same part of the dust, $\frac12$ divided by $2^n$. The stick itself is only a little longer.

:::atom ana.length.dust | How much of a stick is dust
Each of the $2^n$ sticks after $n$ steps has the length $\frac12\left(\frac1{2^n} + \frac1{4^n}\right)$. The dust in it has the length $\frac12 \cdot \frac1{2^n}$. So the dust makes up the part

$$\frac1{1 + 2^{-n}}$$

of the stick.
:::

For the whole stick this is one half. For the next two it is $\frac23$, then $\frac45$, then $\frac89$. The smaller the stick, the more of it is dust. Follow the sticks that contain one grain, step after step: the gaps nearly disappear! [They are still there][^share], but the part of the stick that they take up goes to $0$. Something like this is true for every measurable set $A$. For almost every point $x$ of $A$, the part of the interval from $x - r$ to $x + r$ that belongs to $A$ goes to $1$ when $r$ goes to $0$. This is [another story][^near].

[^share]: ![share]
  A stick after $0$, $1$, $2$ and $3$ steps, each drawn equally long. The dark part shows how much of its length is dust.

[^near]: [The theorem](/atom/ana.lebesgue.differentiation) speaks of sets that one gets from intervals step by step. Every measurable set differs from such a set only by a [set of length $0$](/atom/ana.lebesgue.existence).

And if the cuts had been larger? Take out $\frac13$, then twice $\frac19$, then four times $\frac1{27}$. This is $\frac13 + \frac29 + \frac4{27} + \cdots = 1$. Now the dust that remains has length $0$. It is [the Cantor set][^cantor]. It looks like the other dust, and it still contains more points than any list.

[^cantor]: Its points are the numbers that can be written in base three with the digits $0$ and $2$ only. [More about it](/atom/ana.measure.cantor-set)

::drills dust

::live ana-length/into-the-dust

## What a measurable set looks like

To cut every set without loss is a condition that is easy to use. But it is hard to imagine, for who knows all sets $T$? There is another description, and it needs only one set at a time.

:::atom ana.length.open-outside | A tight coat
A set $A$ of real numbers is measurable if and only if for every $\varepsilon > 0$ there is an open set $O$ that contains $A$ and for which $\lambda^*(O \setminus A) < \varepsilon$.
:::

:::pause
Let $A$ be measurable with $\lambda^*(A)$ finite. Find $O$. You need one good cover and one good cut.
+++
Take a cover of $A$ that costs less than $\lambda^*(A) + \frac\varepsilon2$. Make its intervals open and a little longer, for at most $\frac\varepsilon2$ more. Their union $O$ is open and costs less than $\lambda^*(A) + \varepsilon$. Now cut $O$ by $A$: $\lambda^*(O) = \lambda^*(A) + \lambda^*(O \setminus A)$. So $\lambda^*(O \setminus A) < \varepsilon$.
:::

For *every* set $A$ of finite outer length, measurable or not, there is an open set $O$ around it that costs less than $\lambda^*(A) + \varepsilon$. But only if $A$ cuts $O$ well does it follow that the difference $O \setminus A$ is cheap. [The other direction][^other], and sets of infinite length, need a few lines more.

[^other]: [The whole proof](/atom/ana.length.open-outside). One uses that open sets cut well, and that a set is measurable if it differs from measurable sets by as little as one likes.

So the measurable sets are the sets that one can dress tightly in open sets. We have never met a set for which this is impossible. Is there one? [There is](/atom/set.size.vitali), but to find it one makes endlessly many choices without a rule. For everything built from intervals step by step, the question does not come up.

:::write proof proof | From memory
Let $A_1, A_2, \dots$ be sets that cut every set well, no two of them with a common point. Show that the outer length of their union is the sum of their outer lengths.
+++ hint
Cut the union $A$ itself, first by $A_1$, then the rest by $A_2$, and so on. What do you know after $n$ cuts?
+++
Let $A$ be the union. Cut $A$ by $A_1$, the rest by $A_2$, and so on up to $A_n$. No cut loses anything. As the sets have no common points, the pieces are $A_1, \dots, A_n$ and a rest. So $\lambda^*(A) \ge \lambda^*(A_1) + \cdots + \lambda^*(A_n)$. This holds for every $n$, so $\lambda^*(A)$ is at least the endless sum. It is not larger, because covers of all $A_n$, the $n$-th one at most $\frac\varepsilon{2^n}$ too expensive, together cover $A$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The size of a set is the price of its cheapest covers. Finitely many intervals are too few for that, and a sequence is right.
- To cover sequences of sets, share a small budget: $\frac\varepsilon2$, $\frac\varepsilon4$, $\frac\varepsilon8$ and so on.
- That an interval costs its length is the one fact that needs the line without gaps.
- Ask of a set that it cuts every other set without loss. Then parts add up, along sequences too.
- To know the length of what remains, look at what was taken away. And a set can have a positive length without containing any interval of positive length.
:::

## Problems

:::write anylength short | A dust of any length
Let $0 < s < 1$. Change the sizes of the cuts so that the dust has the length $s$. Is there always enough room for the cuts?
+++ hint
Multiply all cuts by the same number.
+++
In step $n$ cut pieces of length $\frac{2(1 - s)}{4^n}$. All cuts together have the length $2(1 - s) \cdot \frac12 = 1 - s$. Before step $n$ the sticks have together the length $s + \frac{1 - s}{2^{n-1}}$, and there are $2^{n-1}$ of them. So each is longer than $\frac{1 - s}{4^{n-1}} = \frac{4(1 - s)}{4^n}$, twice as long as the cut. There is always room.
:::

:::write twosmall proof | Two kinds of small
1. Let $\varepsilon > 0$. Find an open set $O$ of length at most $\varepsilon$ that has points in every interval of positive length, however short.
2. Show that the line is a union of two sets, one of length $0$, and the other one a union of countably many closed sets that contain no interval of positive length.
+++ hint
Umbrellas. For the second part take one $O$ for each of $\varepsilon = 1, \frac12, \frac13, \dots$ What do all of them have in common?
+++
1. Write all fractions in a list and put an open interval of length $\frac\varepsilon{2^n}$ around the $n$-th one. The union is open, costs at most $\varepsilon$, and contains all fractions.
2. Let $O_k$ be such a set for $\varepsilon = \frac1k$, and $N$ what all $O_k$ have in common. Then $\lambda(N) \le \frac1k$ for every $k$, so $\lambda(N) = 0$. The complement of $N$ is the union of the complements of the $O_k$. Each of these is closed and contains no fraction, so it contains no interval of positive length. ([The problem on its own](/atom/x.ana.length.two-kinds-of-small).)
:::
