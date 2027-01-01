---
id: dev.set.size.continuum.weaving-two-decimals
title: Has a square more points than its side?
status: draft
commission: the reading "which-sets-are-as-large-as-line" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.size.continuum.weaving-two-decimals/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

To say where a point of a square lies, one usually gives two numbers, its coordinates. For a point of its side, one is enough. So the square seems to have far more points than the side.

Now take two numbers between $0$ and $1$, for example $\frac13$ and $\frac17$, and *weave* their decimals. Take one digit from the first, one from the second, one from the first, and so on. From $0.3333\dots$ and $0.1428\dots$ one gets
$$0.31343238\dots$$

Move the point of the square. Then take hold of the mark on the segment below it, and pull it slowly from $0$ towards $1$. (The picture calculates with three digits for each of the two numbers.)

::live set-size/weave

:::write guess line | More, or equally many?
Can both numbers be read off from the woven one? What does this say about the number of points of the square and of its side? And what is the price: what does weaving destroy?
:::

In 1877 Georg Cantor sent Richard Dedekind a proof of what we are going to show. "I see it, but I do not believe it", he wrote.

## Two maps instead of one

Let the square consist of the points $(x,y)$ with $0\le x<1$ and $0\le y<1$, and let the side be the set of the numbers $t$ with $0\le t<1$. Some numbers have two decimals, such as $0.5000\dots=0.4999\dots$ We [forbid those that end in nines for ever](/read/dev.set.numbers.unique.three-books). Then each number has exactly one.

Can the *number* that we have woven come from another pair? Its decimal does not end in nines for ever, for then those of $x$ and of $y$ would do so too. So it is the one decimal of this number that is allowed. Its digits at the odd places give $x$ back, and the others give $y$. So different points of the square go to different points of the side. *The square is not larger than its side.*

:::pause no
Does every point of the side come from a point of the square? Try $\frac1{11}=0.090909\dots$
+++
No. To get $\frac1{11}$ one would need $x=0.000\dots$ and $y=0.999\dots$, and this decimal is forbidden. (It would mean $y=1$, a point that does not belong to our square.) So weaving is injective, and it is not a bijection.
:::

Cantor, too, had begun with weaving, and it was Dedekind who showed him that some numbers are never reached. He had to [find another proof](https://doi.org/10.4169/amer.math.monthly.118.03.198). (One can also mend the weaving itself. A problem at the end shows an elegant way.)

Today nobody has to mend anything. In the other direction there is a map that needs no idea at all: $x\mapsto(x,0)$. So each of the two sets fits into the other, and [two injective maps are enough](/read/dev.set.match.two-parts.disc-and-square).

> A square has exactly as many points as its side.

And the whole line? By $x\mapsto\frac{x}{1+|x|}$ it is squeezed [between $-1$ and $1$][^squeeze], and different numbers stay different. Halve this and add $\frac12$, and the line lies between $0$ and $1$. So the line fits into the side, and the plane fits into the square, if one squeezes both coordinates. Now everything fits into everything. Line, segment, square and plane have the same size. Weave three numbers, and space has it too.

[^squeeze]: ![squeeze]
  The numbers $0,\pm1,\pm2,\dots$ and their places between $-1$ and $1$. If $x$ is positive, its place is $1-\frac1{1+x}$, so it grows with $x$ and never reaches $1$.

:::recall guess
Both numbers can be read off, so the square has no more points than its side. The price is *nearness*. When you pulled the mark a little further, the point jumped from the top of one column to the foot of the next. And where the coloured patch around a point lay in more than one field, it was torn into pieces, and some of them may lie far apart on the segment.
:::

:::note
*And what is kept?* In the picture of the square above, pull the mark to $0.37$ or a little further, and $37$ of the hundred fields are filled. If the first two digits of the woven number are fixed, then the first digit of $x$ and the first digit of $y$ are fixed, and the point may lie anywhere in one field, a hundredth of the square. In the same way the first $2n$ digits fix a small square with the area $10^{-2n}$. So if $t$ has a finite decimal, the points whose woven number is less than $t$ fill a part of the square with the area $t$: write $t$ with $2n$ digits and count the small squares. Weaving tears neighbours apart, but it respects these areas.
:::

::drills weaving

## Known from a list of answers

Can one weave *endlessly many* numbers into one? Taking turns does not work, since the first number would never get its second turn. But there is a better way to see all this. Forget the digits, and ask what a number *is*.

A real number $x$ is known if one knows for each fraction $q$ whether $q<x$. For between two different numbers there is a fraction. So $x$ is known from [a list of yes-or-no answers][^list], and such a list is the same as a subset of $\mathbb N$. This gives an injective map from $\mathbb R$ to $\mathcal P(\mathbb N)$. In the other direction we have seen that [rows of zeros and ones are numbers](/read/dev.set.match.missing-set.never-on-the-list), if they are read in base ten. So
$$|\mathbb R|=|\mathcal P(\mathbb N)|.$$

[^list]: One question for each fraction, positive or not. The positive fractions [fit into a list](/read/dev.set.match.next-fraction.no-fraction-twice). Put $0$ in front, and after each positive fraction the negative one, and all fractions are in one list. So the answers form an endless row of yes and no.

Now this is a test. *A set of things is not larger than the line if one fixed rule gives each thing a list of yes-or-no answers, and different things different lists.* We say then that each thing is *known from* its list. Think of the game in which one has to guess a thing by twenty questions, and let it go on for ever.

Take the sequences $(x_0,x_1,x_2,\dots)$ of real numbers. Each member is known from a list of answers. So the sequence is known from a list of lists, that is, from [a table][^table]. And the places of a table fit into one list. So one list of answers is enough for the whole sequence, and there are no more sequences of real numbers than real numbers.

[^table]: ![table]
  Row $m$ holds the answers about $x_m$. Here the questions are asked for the fractions $0, 1, -1, -\frac12, 2$ first, and then for all others. The four rows can begin like this for $x_0=\frac12$, $x_1=-\frac34$, $x_2=\frac32$ and $x_3=-\frac14$. Walk through the table along the slanting lines, and write down all answers in this order. From this list one can fill in the table again.

:::pause
Did the numbers $x_m$ have to be real numbers?
+++
No. It was only used that a fixed rule gives a list of answers to each thing that may occur as a member, and different lists to different things. So the same holds for sequences of points of space, for sequences of sets of natural numbers, and even for sequences of sequences of real numbers.
:::

::drills codes

## Functions

A function $f:\mathbb R\to\mathbb R$ has a value at each real number. These are far too many answers for a list. Even if $f$ takes only the values $0$ and $1$, it says yes or no to every real number, so it is a subset of $\mathbb R$. Hence there are at least as many functions as subsets of $\mathbb R$, and these are [more than real numbers](/read/dev.set.match.missing-set.never-on-the-list).

And if $f$ must be *continuous*?

:::write continuous line | One word less or more
Does the word *continuous* make the set of functions smaller, so that it has the size of the line? Or are there still more continuous functions than numbers?
:::

A continuous function respects limits: if $x_n\to x$, then [$f(x_n)\to f(x)$](/read/dev.ana.near.limits.distances-alone). Every real number is a limit of fractions. So if one knows $f(q)$ for all fractions $q$, one knows $f$ everywhere. The fractions form a list, and so $f$ is known from a *sequence* of real numbers. Such sequences are as many as the real numbers. And there are at least as many continuous functions, since every constant is one.

:::recall continuous
One word makes the difference. All functions are more than the numbers. The continuous ones are exactly as many.
:::

:::atom set.size.continuum | Sets with the size of the line
Let $n\ge1$. The sets
$$\mathbb R,\quad\mathcal P(\mathbb N),\quad\mathbb N^{\mathbb N},\quad\mathbb R^n,\quad\mathbb R^{\mathbb N},\quad C(\mathbb R)$$
have the same size. Here $\mathbb N^{\mathbb N}$ and $\mathbb R^{\mathbb N}$ consist of the sequences, and $C(\mathbb R)$ of the continuous functions $\mathbb R\to\mathbb R$. The set of all functions $\mathbb R\to\mathbb R$ is larger.
:::

The set $\mathbb R^n$ contains a copy of $\mathbb R$ and fits into $\mathbb R^{\mathbb N}$. Only $\mathbb N^{\mathbb N}$ is left. It contains the rows of zeros and ones, and it is a part of $\mathbb R^{\mathbb N}$. The rows are as many as the real numbers, and so are the sequences in $\mathbb R^{\mathbb N}$. What lies between two sets of the same size has this size too.

So $\mathbb N$ has as many subsets as there are real numbers. Can one find just as many *infinite* subsets of which any two [share only finitely many numbers](/read/dev.set.size.almost-disjoint.room-for-one-more-club)?

:::note
*Is there anything in between?* This size is called the *cardinality of the continuum*. It is larger than that of the natural numbers. Is there a set of real numbers that is larger than $\mathbb N$ and smaller than $\mathbb R$? Cantor believed that there is none, and this is called the *continuum hypothesis*. Kurt Gödel showed in 1938 that it cannot be refuted from the usual axioms of set theory, and Paul Cohen in 1963 that it cannot be proved from them, provided that these axioms contain no contradiction.
:::

::drills functions

## Why a square is not a line all the same

If all that counts is the number of points, a square, its side and space are the same. Yet nobody would take one for the other. Weaving tore neighbours apart. Could a cleverer map avoid this? Let us ask for a map from the square to the line that is injective *and* continuous. Think of it as a height that is given to each point of the square. Then no two points may be equally high. Is there such a height?

Take any height that changes continuously, for example this one. Each curve joins points that are equally high, and the line below shows the heights. Two walkers want to change places, and *at no moment may they be equally high.*

::live set-size/walkers

If both are equally high at the beginning, there is nothing left to show. Otherwise one walker is higher than the other. At the end, when they have changed places, it is the other way round. Let $h$ be the height of the second minus the height of the first. It changes continuously, [without skipping a value](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran), and at the end it is the negative of what it was. So at some moment it was $0$. Then both were equally high, *and they stood at two different points*, if they never met.

(For the space $X$ think of a part of the plane, such as our square.)

:::atom ana.cont.changing-places | Two points that change places
Let $f$ be a continuous function on a space $X$ with real values. If two points of $X$ can change places by continuous ways without ever being at the same point, then $f$ takes some value at two different points.
:::

In a square two points can change places without meeting: let both run [half way round a circle][^circle]. So no continuous function from the square to the line is injective, however cleverly it is made. On a line two points cannot pass each other. *This is the difference between a line and a square, and no counting can see it.*

[^circle]: ![circle]
  Two opposite points of a circle change places. They are at opposite points all the time. So every continuous function on a circle has the same value at some two *opposite* points. If the temperature along the equator changes continuously, there are at every moment two opposite places on it that are equally warm.

:::pause
For once, let the segment have both its ends, and let the square have all its edges. Then there is a continuous map from the segment that [reaches every point of the square](/read/dev.top.compact.peano-curve.yes-and-no). Does this contradict what we have found?
+++
No. That map goes in the other direction, and it comes to some points of the square more than once. If it came to each point only once, its inverse would be a bijection from the square to the segment. This inverse would even be continuous. (That is a theorem about continuous bijections from a segment with both its ends, which we quote. Without the ends it would be false.) And that we have just excluded, since a circle has room in this square too.
:::

That counting is not all was Dedekind's answer to Cantor in 1877. The matching of the segment with the square must be discontinuous, he wrote, and he expected that a bijection which is continuous in both directions never leads from one dimension to another. He was right. For the dimensions $1$ and $2$ we have proved it. For all dimensions it was first proved by L. E. J. Brouwer in 1911, and this is much harder.

::drills places

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two numbers can be woven into one. So line, segment, square, plane and space have the same number of points.
- A code need not be a bijection. An injective map in each direction is enough.
- A set is not larger than the line if a fixed rule gives each of its things a list of yes-or-no answers, and different things different lists.
- A continuous function is known from its values at the fractions. So the continuous functions on the line are as many as the real numbers, and all functions are more.
- A continuous function from a square to the line takes some value twice, because two points of a square can change places without meeting.
:::

## Problems

:::write memory proof | From memory
Prove that the set of all sequences of real numbers has the size of $\mathbb R$.
+++ hint
How is a single real number known from a list of yes-or-no answers?
+++ hint
How does one put a list of lists into one list?
+++
To a real number $x$ belongs the set of all fractions $q<x$. Different numbers have different sets, because there is a fraction between them. The fractions form a countably infinite set. So there is an injective map from $\mathbb R$ to $\mathcal P(\mathbb N)$.

If $(x_0,x_1,\dots)$ is a sequence of real numbers, let $A_m\subseteq\mathbb N$ be the set that belongs to $x_m$. The set $\lbrace(m,k):k\in A_m\rbrace$ of pairs determines all $A_m$, and so all $x_m$. This is an injective map from $\mathbb R^{\mathbb N}$ to the set of subsets of $\mathbb N\times\mathbb N$. Since $\mathbb N\times\mathbb N$ is countably infinite, there is also an injective map to $\mathcal P(\mathbb N)$.

The set $\mathcal P(\mathbb N)$ fits into $\mathbb R$: send $A$ to the number whose decimal has the digit $1$ at the places $n+1$ with $n\in A$ and $0$ at all others. So $\mathbb R^{\mathbb N}$ fits into $\mathbb R$. Conversely $x\mapsto(x,x,x,\dots)$ is an injective map from $\mathbb R$ to $\mathbb R^{\mathbb N}$. By the theorem of Cantor, Schröder and Bernstein the two sets have the same size.
:::

:::write mended proof | Weaving without a fault
Now let the side consist of the numbers $t$ with $0<t\le1$, and the square of the pairs of such numbers. Write each number with the decimal that does *not* end in zeros for ever, so $\frac12=0.4999\dots$ and $1=0.999\dots$ Cut each decimal into blocks: a block ends at each digit that is not $0$. For example
$$0.3004071\dots$$
is cut into
$$3\;|\;004\;|\;07\;|\;1\;|\dots$$
Weave the *blocks* of two numbers. Show that this is a bijection from the square to its side.
+++ hint
Can every such decimal be cut into endlessly many blocks? And what do you get if you put any endless row of blocks together?
+++
A decimal that does not end in zeros for ever has endlessly many digits that are not $0$. So it is cut into an endless row of blocks, and each block consists of some zeros, perhaps none, and one digit that is not $0$. Conversely every endless row of such blocks gives a decimal that does not end in zeros for ever, and cutting it gives the same blocks again. Each number $t$ with $0<t\le1$ has exactly one decimal of this kind. So these numbers are matched with the endless rows of blocks.

Weaving makes one row of blocks $c_1,c_2,c_3,\dots$ from two, $a_1,a_2,\dots$ and $b_1,b_2,\dots$, namely $a_1,b_1,a_2,b_2,\dots$ This can be undone for *every* row: $a_k=c_{2k-1}$ and $b_k=c_{2k}$ are again endless rows of blocks. So it is a bijection.

Single digits went wrong above, where endless nines were forbidden, because the digits at the even places could all be nines. Here endless zeros are forbidden, and single digits would go wrong in the same way, because the digits at the even places could all be zeros. Blocks cannot be used up in this way, since each brings a digit that is not $0$.
:::

In the last problem a set of real numbers is called *open* if around each of its points a whole interval lies in it.

::problem x.set.match.how-many
