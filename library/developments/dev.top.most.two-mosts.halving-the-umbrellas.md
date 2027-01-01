---
id: dev.top.most.two-mosts.halving-the-umbrellas
title: Can most points lie in a set of length zero?
status: draft
commission: the reading "what-does-most-mean" of the inquiry "baire" in docs/proposals/levels
checks: dev.top.most.two-mosts.halving-the-umbrellas/checks/
mathematics: dev.top.most.two-mosts.halving-the-umbrellas/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Toss a fair coin for ever, each time independently of all the others, and write $1$ for heads and $0$ for tails. What happens to the share of heads? [The law of large numbers](/atom/ana.measure.strong-law) says: with probability $1$ it tends to $\frac12$.

Now play a game with the same sequences. We write one together, in turns, and at each turn one may write as many results as one likes, but only finitely many. I want the share of heads to have no limit. You want it to have one.

You begin with $1000$ results, as you please. I go on with $99\,000$ heads. Of the $100\,000$ results written so far at least $99\,000$ are heads, so their share is at least $\frac{99}{100}$. It is your turn.

:::write guess line
Can you still win? What would you write?
:::

You may bring the share back to $\frac12$, and then write heads and tails in turn for a million results. It is $\frac12$ again after each pair, and hardly leaves it in between. That will not help you. When my turn comes, I write tails until the share is below $\frac1{100}$. The next time heads until it is above $\frac{99}{100}$, then tails again. However long your part was, mine can be longer. You see the share return to $\frac12$ again and again, and you never see it stay.

In the tool you begin with $500$ heads and $500$ tails. In exact arithmetic each of my turns ends when the share is $\frac{99}{100}$ or $\frac1{100}$, and one more result of the same kind would take it past that bound. Very large counts are only approximate in the tool.

::live top-most/coin-game

So in one sense nearly all sequences have the share $\frac12$. In another sense nearly none has a share at all. Both statements are about the same sequences, and both are right.

## Most sequences

Let us first say exactly what the game shows. In what sense do *most* sequences have no share?

We know [a sense of the word][^most] for complete metric spaces: most points have a property if those without it form a meagre set. So the sequences must become points of a space. When are two of them near each other? In the game it was the beginning that had already been written. So let two sequences be near if they agree for a long time: put $d(x, y) = \frac1{2^n}$ if the $n$th place is [the first at which they differ][^tree], and $d(x, x) = 0$. This is a distance: if $x$ and $y$ agree at the first $r$ places, and $y$ and $z$ too, then so do $x$ and $z$. So $d(x, z)$ is at most the larger one of $d(x, y)$ and $d(y, z)$.

[^most]: A closed set without a ball is *nowhere dense*, and [a union of countably many nowhere dense sets](/read/dev.top.most.baire.keep-some-room) is *meagre*. In a complete space no ball is meagre. That is Baire's theorem.

[^tree]: ![tree]
  All sequences with the same beginning form a ball. The two that are marked differ at the third place.

This space is complete. For if the members of a sequence of sequences come closer and closer to each other, then at each place the entries stand still in the end, and these final entries make the limit. And a ball consists of all sequences with a given beginning.

:::pause
Let $G$ be the set of all sequences for which at some place after the thousandth the share of heads is above $\frac{99}{100}$. Is $G$ open? Is it dense?
+++
*Open.* If the share is above $\frac{99}{100}$ after $n$ results, then every sequence with the same first $n$ results has this property. *Dense.* Whatever the beginning is, one can go on with heads until the share is above $\frac{99}{100}$. So there is a member of $G$ in every ball. My move in the game is the proof.
:::

The same is true with any other positive integer $N$ in place of a thousand, and with any bound $1 - \frac1k$ in place of $\frac{99}{100}$, where $k$ is a positive integer too. It is true for tails, too. These are countably many open dense sets, and they are enough. Most sequences lie in all of them.

:::atom top.most.no-share | No share
For most sequences $x$ of zeros and ones the share of ones among the first $n$ entries comes as near to $0$ as you like and as near to $1$ as you like, again and again when $n$ grows. In particular it does not converge.
:::

A finite beginning decides nothing here. For the law of large numbers it is just the same: also there the first million tosses do not matter. The difference lies elsewhere. Chance asks *how often* one would meet a sequence. The game asks *whether one can still get there*: whether after any beginning a goal can be reached for good by finitely many more results, and this for each of countably many goals.

::drills game

## The same for the points of a line

Perhaps this has to do with games and coins, and on the line the two senses agree? There the word for *negligible* that belongs to chance is *length zero*.

A set of numbers has *length zero* if for every $\varepsilon > 0$ it can be covered by countably many open intervals whose lengths together make less than $\varepsilon$. And [length is not a trick][^cover]: an interval from $a$ to $b$ cannot be covered by countably many open intervals that are together shorter than $b - a$.

[^cover]: This [needs a proof](/read/dev.ana.line.equivalent-forms.six-promises), since one might cover all fractions of the interval with much less.

Remember the umbrellas. The fractions of a metre stand on a list, and over the first we open an umbrella one millimetre wide, over the second one half as wide, and so on. All together they are two millimetres wide. It rains, and nearly the whole metre gets wet. But the dry places are an *open* set, and there are some near every point of the metre, for there are fractions everywhere. The wet places are a closed set that contains no interval of positive length.

So far this is only strange. Now [halve all the umbrellas][^halved], and let it rain again. Halve them once more, and so on for ever.

[^halved]: ![halved]
  The first umbrellas, not to scale, at four stages. Each stage is half as wide as the one above it.

:::pause
Who stays dry at every stage?
+++
The fractions, certainly. Each has its own umbrella, and stands under the middle of it. Is that all? One would think so, since the umbrellas shrink to nothing. But the dry places of each stage are an open dense set. By Baire's theorem most points of the metre lie in *all* of them, and these are more than fit on a list. So besides the fractions there are many others who never get wet. Such a point stands now under the umbrella of one fraction and later under that of another, and among these fractions there are some as near to it as you like.
:::

Let $B$ be the set of all who always stay dry. After $m$ halvings they are all under umbrellas of a total width of $\frac{2}{2^m}$ millimetres, and this is as small as we like. So $B$ has length zero. And let $A$ be the set of all others, who get wet sooner or later. The places that are wet at stage $m$ form a closed set without an interval of positive length, so $A$ is a union of countably many such sets. It is meagre.

In the tool the fractions are listed by their denominators, and two of the points are no fractions. When one of these is wet, [no umbrella of the whole list][^whole-list] is over it, though the computer can try only finitely many.

::live top-most/umbrellas

[^whole-list]: Let $x$ be $\sqrt{0.11}$ or $\sqrt{0.5}$, and put $a = 100x^2$, which is $11$ or $50$. Neither is a square, so $x$ is no fraction, and for a fraction $\frac pq$ from $0$ to $1$ the integer $aq^2 - 100p^2$ is not $0$. So $|x - \frac pq| = \frac{|aq^2 - 100p^2|}{100q^2(x + p/q)} \ge \frac1{200q^2}$. The $k$th fraction of the list has a denominator of at most $k$. Its umbrella reaches at most $\frac1{2^{k+1}}$ to each side, and from $k = 15$ on this is less than $\frac1{200k^2}$: it is so for $15$, and at each further step $2^{k+1}$ doubles, while $k^2$ grows by a smaller factor. So only the first $14$ umbrellas have to be tried.

So the metre is cut into two heaps. [On the one scale][^scales], which weighs length, $B$ is nothing and $A$ is all. On the other, which weighs room, $A$ is nothing and $B$ is all.

[^scales]: ![scales]
  Two scales and the same two heaps.

For the whole line one lists all fractions.

:::atom top.most.two-mosts | Two heaps
The line is the union of two sets $A$ and $B$ without a common point such that $A$ is meagre and $B$ has length zero. And neither sense is empty: an interval $[a, b]$ with $a < b$ is not meagre, and it does not have length zero.
:::

::drills heaps

## How far are the two apart?

They are both reasonable. In both senses a single point is negligible, a part of something negligible is negligible, and countably many negligible sets are negligible together. Whoever proves that something exists because most things are like it needs only these three rules, and that not everything is negligible.

:::pause
Why are countably many sets of length zero of length zero together?
+++
Cover the first by intervals of total length less than $\frac\varepsilon2$, the second by intervals of total length less than $\frac\varepsilon4$, and so on. All these intervals are again countably many, and their lengths together make less than $\varepsilon$.
:::

But neither implies the other, as the two heaps show, and one must say which one means. Here is where some sets belong.

| A set of numbers from $0$ to $1$ | Has it length zero? | Is it meagre? |
| --- | --- | --- |
| the fractions | yes | yes |
| [Cantor's dust](/read/dev.ana.length.dust.half-a-stick) | yes | yes |
| those that are not fractions | no | no |
| those that are wet at the first stage | no | yes |
| those that are dry at every stage | yes | no |

One sentence connects the two after all. *If a set is closed and has length zero, it is nowhere dense.* For it contains no interval of positive length. So a set that is negligible for length and yet full of room cannot be closed, and not even a union of countably many closed sets. The set $B$ is of another kind: it is an intersection of countably many open sets.

Now the coins and the line meet. A number between $0$ and $1$ has binary digits, zeros and ones, and to choose the number at random, evenly from the whole interval, is to toss a fair coin for its digits. In the sense of length, almost every number has the digit $1$ with the share $\frac12$. Even more is true: for almost every number, in every integer base $b \ge 2$ and for every positive integer $m$, each block of $m$ digits occurs with its fair share $\frac1{b^m}$ in the limit. Such numbers are called [normal](/atom/prob.limits.normal-numbers). In our other sense most numbers have no share of ones at all.

:::pause
Prove the last sentence. Which open dense sets of numbers would you take?
+++
Let $G$ be the set of all $x$ between $0$ and $1$ that lie in the inside of some interval of the following kind: all its numbers have the same first $n$ binary digits, with $n \ge N$, and the share of ones among these is above $1 - \frac1k$. Here $N$ and $k$ are positive integers. This is an open set. It is dense, for in every interval of positive length there is one in which the first $l$ digits are fixed, and in this one the numbers that go on with many ones. In the same way with zeros. For all $N$ and $k$ these are countably many sets. Most numbers lie in all of them, and they have no share.
:::

So *most numbers are normal* is a theorem, and *most numbers are not normal* is a theorem. They do not contradict each other. The word was used for two things.

::drills both

:::recall guess
This was your guess about the game. Compare:
:::

You can bring the share back to $\frac12$ as often as you like, but you cannot keep it near $\frac12$ against me. When nobody interferes and only the fair coin decides, the law holds with probability $1$. So the law speaks about chance, and the game about what a player can still bring about after any beginning.

:::write whole-proof proof | The two heaps, with nothing in front of you
Cut the line into two sets $A$ and $B$ such that $A$ is meagre and $B$ has length zero. Prove both.
+++ hint
Put short open intervals around all rational numbers.
+++
Let $q_1, q_2, \dots$ be a list of all rational numbers. For $m \ge 1$ let $U_m$ be the union over all $k$ of the open intervals with the centre $q_k$ and the length $\frac1{2^{k+m}}$. Let $B$ be the set of all numbers that lie in every $U_m$, and $A$ the set of all others.

The intervals of $U_m$ cover $B$, and their lengths have the sum $\frac1{2^m}\bigl(\frac12 + \frac14 + \cdots\bigr) = \frac1{2^m}$. So $B$ has length zero.

$A$ is the union of the complements of $U_1, U_2, \dots$ Each $U_m$ is open, so its complement is closed. And the complement contains no rational number, so it contains no interval of positive length. Hence $A$ is a union of countably many nowhere dense sets, which means that it is meagre.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- *Negligible* can be meant in several senses that all follow the same rules. Say which one you mean.
- For chance, ask how much. For room, write the property as countably many goals, and ask for each of them whether after every finite beginning finitely many more steps reach it for good.
- A set can be open and dense and still very short. Countably many of them can have only a set of length zero in common, and yet most points.
- A proof about most points in one sense does not settle the question in the other. Try both. The answers may agree, and they may be opposite.
:::

## Problems

:::write thick-dust proof | A dust with length
Find a closed set in $[0, 1]$ that contains no interval of positive length and that cannot be covered by countably many open intervals with a total length less than $\frac{99}{100}$.
+++ hint
You have already seen such a set get wet.
+++
Let $q_1, q_2, \dots$ be the fractions in $[0, 1]$, and let $U$ be the union of open intervals around them with the lengths $\frac1{200}, \frac1{400}, \frac1{800}, \dots$ These lengths have the sum $\frac1{100}$. Let $K$ be the part of $[0, 1]$ outside $U$. It is closed, and it contains no interval of positive length, since it contains no fraction.

Suppose that countably many open intervals of a total length $s < \frac{99}{100}$ cover $K$. Together with those of $U$ they cover $[0, 1]$, and all the lengths make $s + \frac1{100} < 1$. But open intervals that cover $[0, 1]$ have lengths with a sum greater than $1$. So this is impossible.
:::

:::write every-word proof | Every word, again and again
Show that for most sequences of zeros and ones the following holds: *every* finite word of zeros and ones with at least one letter, for instance $0110001$, occurs in the sequence infinitely often as a block. Is it also true with probability $1$, if one tosses a fair coin?
+++ hint
For one word $w$ and one number $N$, let $G_{w,N}$ be the set of all sequences in which $w$ occurs somewhere after the $N$th place.
+++ hint
For the second question cut the sequence into blocks of the length of $w$.
+++
The set $G_{w,N}$ is open: whether $w$ occurs at a certain place depends on finitely many entries. It is dense, since after any beginning one can write some more entries, and then $w$. There are countably many such words $w$ and numbers $N$. By Baire's theorem most sequences lie in all $G_{w,N}$, and in these every word occurs after every place, so infinitely often.

It is also true with probability $1$. Let $w$ have the length $l \ge 1$. After the $N$th place cut the sequence into blocks of length $l$. Each block is $w$ with the probability $\frac1{2^l}$, independently of the others. So the probability that none of the first $r$ blocks is $w$ is $\bigl(1 - \frac1{2^l}\bigr)^r$, which tends to $0$. Hence $w$ occurs after the $N$th place with probability $1$. Countably many sets of probability $0$ have together the probability $0$. Here the two senses of *most* agree.
:::

::problem x.top.most.liouville
