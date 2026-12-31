---
id: dev.ana.measure.hahn-banach.price-of-a-pear
title: What may a new measurement show?
status: draft
commission: the reading "there-enough-continuous-linear-measurements" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.measure.hahn-banach.price-of-a-pear/checks/
mathematics: dev.ana.measure.hahn-banach.price-of-a-pear/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A dealer trades only in two kinds of baskets.

- A basket of $3$ apples and $1$ pear costs $10$. The dealer takes it back for $9$.
- A basket of $1$ apple and $2$ pears costs $9.50$. The dealer takes it back for $8$.

You open a stall next door. You put a price on every single apple and every single pear, and at this price you both buy and sell. An apple costs $2$ with you.

:::write guess line
What may a pear cost, if nobody shall be able to earn money by walking back and forth between the dealer and you? Guess: one price, several prices, or none at all?
:::

::live ana-banach/dealer

## Nobody earns

Suppose that a pear costs $3.90$ with you. Then somebody buys the second basket for $9.50$, unpacks it, and sells you the fruit for $2 + 2 \cdot 3.90 = 9.80$. That is $0.30$ for a short walk, and they will come again.

:::pause bounds
Now suppose that a pear costs $q$. Each basket can be carried in both directions. Which four conditions do you get, and which prices are left?
+++
The fruit of the first basket is worth $6 + q$ with you. This must be at most $10$, or people carry baskets from the dealer to you. It must be at least $9$, or they carry fruit from you to the dealer. So $3 \le q \le 4$.

The fruit of the second basket is worth $2 + 2q$, and this must lie between $8$ and $9.50$. So $3 \le q \le 3.75$.

All prices from $3$ to $3.75$ are left.
:::

:::recall guess
This was your guess. If it was "one price", you are in good company: two baskets, two kinds of fruit, that looks like two equations. But the dealer keeps a margin, and the margin leaves room.
:::

Now without fruit. Let $p(x)$ be the least amount of money for which one can get the heap $x$ of apples and pears from the dealer. [Parts of baskets are allowed][^parts], and so is giving something back. If $p(x)$ is negative, one receives money. Two things are clear about $p$, whatever the dealer's prices are, as long as nobody can earn from the dealer alone:

$$p(x + y) \le p(x) + p(y), \qquad p(tx) = t\,p(x) \text{ for } t \ge 0 .$$

One can get $x + y$ by getting first $x$ and then $y$, and perhaps there is a cheaper way. Such a function is called *sublinear*. It need not be symmetric: getting a pear from the dealer costs $p(v) = 3.90$, and for giving one away one receives only $2.80$, so $p(-v) = -2.80$.

[^parts]: A pear is three fifths of the second basket without one fifth of the first. This costs $\frac35 \cdot 9.50 - \frac15 \cdot 9 = 3.90$. For the opposite deal one pays $\frac15 \cdot 10$ and receives $\frac35 \cdot 8$. Nothing cheaper is possible. For to get the heap of $a$ apples and $b$ pears one needs, all in all, $\frac{2a - b}5$ of the first basket and $\frac{3b - a}5$ of the second, where a negative number means giving back. Whoever buys more of a basket and returns the rest pays the margin for nothing.

Your prices are a *linear* function $F$ on the heaps: the price of a heap is the sum of the prices of its fruit. If $F(x) \le p(x)$ for every heap $x$, nobody can earn, and otherwise somebody can. [For $-x$ this contains the other direction][^other].

[^other]: $F(-x) \le p(-x)$ says $F(x) \ge -p(-x)$, and $-p(-x)$ is what the dealer pays for $x$.

So this is the question: *a linear function $f$ is known on a subspace $U$, and $f \le p$ there. Can it be continued to the whole space without ever exceeding $p$?* Let us call a linear continuation of $f$, to the whole space or to a part of it, *honest* if it never exceeds $p$. In the example $U$ consists of the heaps of apples alone, and $f$ gives $2$ for each apple.

If $p$ is a [norm][^norm], we ask for a *measurement*, a linear function to the numbers, that never shows more than there is. But we shall need bounds that are no norms.

[^norm]: Then $F \le p$ says the same as $|F(x)| \le \|x\|$, since $\|-x\| = \|x\|$. [Do measurements see all of a vector?](/read/dev.ana.operators.dual-norm.stick-in-the-dark)

::drills sublinear

## One more direction

Let $v$ be a vector outside $U$, the pear. We need one number $c$ for it, and then everything is fixed on the larger space: $u + tv$ gets $f(u) + tc$.

:::pause limits
What does $F \le p$ say about $c = F(v)$, if you apply it to $u + v$ and to $u - v$ for all $u$ in $U$?
+++
From $f(u) + c \le p(u + v)$ comes an upper bound, and from $f(u) - c \le p(u - v)$ comes a lower one:
$$f(u) - p(u - v)\ \le\ c\ \le\ p(u + v) - f(u) .$$
There is one lower and one upper bound for every $u$ in $U$.
:::

That is a crowd of conditions, one from above and one from below for each heap of apples, and $u$ may also contain parts of apples or a number of apples that one owes. Why should there be a number that satisfies all of them? Only a lower bound that is greater than an upper one could spoil it, and [the two may come from different heaps][^crowd] $u$ and $w$. But

$$\begin{aligned}f(u) + f(w) = f(u + w) &\le p\bigl((u - v) + (w + v)\bigr) \\ &\le p(u - v) + p(w + v) .\end{aligned}$$

Move two terms to the other side, and you read: *every lower bound is at most every upper bound.* The pear has cancelled. Suppose that a lower bound, from $u$, were greater than an upper one, from $w$. Then the dealer would give $u - v$ and $w + v$ together for less than $f(u + w)$. That is the heap $u + w$, with no pear in it, and somebody could earn with apples alone.

[^crowd]: ![crowd]
  Lower bounds, drawn from below, and upper bounds, drawn from above, for the price of a pear. Each pair belongs to one number $a$ of apples, here from $-8.5$ to $8.5$. The two lines are at the prices $3$ and $3.75$.

So the supremum of all lower bounds is at most the infimum of all upper bounds. Between them is an interval, perhaps a single point. Take any $c$ from $m$ to $M$, where these are the two ends. For $u + v$ and $u - v$ the condition holds, and [stretching gives all $u + tv$][^stretch].

[^stretch]: For $t > 0$ the vector $u + tv$ is $t$ times $\frac ut + v$, and both $p$ and the linear function get the factor $t$. For $t < 0$ take $\frac u{|t|} - v$.

:::atom ana.duality.freedom | How much freedom there is
Let $p$ be sublinear on a real vector space $X$, let $U$ be a subspace, and let $f : U \to \mathbb R$ be linear with $f \le p$ on $U$. For $v \in X$ let
$$m = \sup_{u \in U}\bigl(f(u) - p(u - v)\bigr), \quad M = \inf_{u \in U}\bigl(p(u + v) - f(u)\bigr) .$$
Then $m \le M$, and the numbers $F(v)$, for all linear $F : X \to \mathbb R$ with $F = f$ on $U$ and $F \le p$ on $X$, are exactly the numbers from $m$ to $M$.
:::

Our calculation shows that no value outside is possible, and that each value inside works for *one* more direction. That it works for the whole of $X$ is still to be shown.

:::write corner proof | How many honest extensions?
In the plane let the length of $(a, b)$ be $p(a, b) = \max(|a|, |b|)$.

1. Let $U$ be the line through $(1, 1)$ with $f(t, t) = t$. Which values may $F(1, 0)$ have?
2. Let $U$ be the line through $(1, 0)$ with $f(t, 0) = t$. Which values may $F(0, 1)$ have?

Draw the square $p \le 1$. What does the difference between the two cases look like there?
+++ hint
In the first case $m = \sup_t\bigl(t - \max(|t - 1|, |t|)\bigr)$. For which $t$ is this largest?
+++
1. We have $t - \max(|t - 1|, |t|) \le t - |t| \le 0$, and for $t = 1$ it is $0$. So $m = 0$. And $\max(|t + 1|, |t|) - t \ge t + 1 - t = 1$, with equality for $t = 0$. So $M = 1$. The values from $0$ to $1$ are possible. The extensions are $F(a, b) = ca + (1 - c)b$ with $0 \le c \le 1$.

2. $m = \sup_t\bigl(t - \max(|t|, 1)\bigr) = 0$ and $M = \inf_t\bigl(\max(|t|, 1) - t\bigr) = 0$. Only $F(a, b) = a$ is possible.

All points at which $F$ shows $1$ form a line that does not enter the inside of the square. In the first case it goes through the corner $(1, 1)$, and there it can be turned, until it lies along a side. In the second it goes through the middle of a side, and there it must lie along the side.
:::

::drills step

## To the end

If the space has a finite basis, a finite number of steps is enough. If there is a sequence $v_1, v_2, \dots$ such that $U$ and these vectors together span a *dense* part of a normed space, one takes one after the other, and [the rest follows by continuity][^dense]. But this is not always so. In [the space of all bounded real sequences][^big] with the supremum norm, and with $U = \{0\}$, no sequence of vectors spans a dense part.

[^dense]: This needs a bound $p(x) \le C\|x\|$. Then $F$ is continuous on the dense part and has exactly one continuous extension. The function $p$ is continuous too, so the bound $F \le p$ survives the limit.

[^big]: To every set of whole numbers belongs a sequence of zeros and ones, and any two of these have the distance $1$. There are more of them than a sequence can hold, so no sequence of vectors comes near to all. And if a sequence spanned a dense part, its finite combinations with fractions as factors, which again form a sequence, would come near to all.

There even a whole sequence of steps does not reach a dense part. One could go on after it, with more steps than fit into a sequence. We rather deal with all directions in one stroke. Look at *all* honest extensions of $f$, to all possible subspaces that contain $U$. Some of them continue others. Suppose that we have one, $(W, g)$, that cannot be continued any more. Then $W$ is the whole space. For if some $v$ were missing, our one step would continue $g$ to $W + \mathbb Rv$.

So everything hangs on the existence of an extension that cannot be continued. This is what [Zorn's lemma][^zorn] gives.

[^zorn]: It says: if a set with an order is not empty, and if every chain in it that is not empty has an upper bound, some element has nothing above it. (Two elements of the set need not be comparable.) The lemma is a form of the axiom of choice.

:::pause chain
What is a chain here, and what is its upper bound?
+++
A chain is here a set of extensions that is not empty and of which any two are comparable: one of them continues the other. Their domains are subspaces, one inside the other, so their union $W$ is again a subspace. [Two vectors of $W$ lie together in one of the domains.][^two] There we use the values that the extension has. Where two of them are defined, they agree. The function on $W$ is linear and at most $p$, since each of these claims concerns only finitely many vectors at a time. And the set of all honest extensions is not empty: $f$ itself, on $U$, belongs to it.
:::

[^two]: If the subspaces are not nested, this can fail. Of the two axes in the plane one contains $(1, 0)$ and the other $(0, 1)$, but their union does not contain the sum $(1, 1)$.

:::atom ana.measure.hahn-banach | The theorem of Hahn and Banach
Let $V$ be a real vector space and $p : V \to \mathbb R$ a function with $p(x + y) \le p(x) + p(y)$ and $p(tx) = t\,p(x)$ for $t \ge 0$. Let $U$ be a subspace and $f : U \to \mathbb R$ linear with $f(x) \le p(x)$ for $x \in U$. Then there is a linear $F : V \to \mathbb R$ with $F = f$ on $U$ and $F(x) \le p(x)$ for all $x \in V$.
:::

This also closes the gap that was left. If $v$ is not in $U$, apply the theorem for any $c$ from $m$ to $M$ to $U + \mathbb Rv$ and the extension with $F(v) = c$. So each of these values is reached on the whole space. If $v$ is in $U$, only the value $f(v)$ is possible. And $u = v$ in the lower bound and $u = -v$ in the upper one show $f(v) \le m \le M \le f(v)$, so the interval is this one point.

What did we pay? The one step is honest work, and it even tells you all possible values. The lemma of Zorn only says that some extension exists. Take for example [the ordinary limit](/read/dev.ana.duality.banach-limit.never-settles) on the convergent sequences. The theorem extends it to all bounded sequences, but its proof gives no rule for calculating the new value at a given bounded sequence.

::drills zorn

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sublinear bound is enough to extend a linear function step by step. It need be neither symmetric nor positive.
- For one new vector there is an interval of possible values. Its ends come from what is already known, and they are reached.
- Lower bounds never exceed upper ones, because the new vector cancels in the sum.
- The union of a chain of honest extensions that is not empty is an honest extension, and $f$ itself is one. So Zorn's lemma gives one that cannot be continued, and by the one step it is defined everywhere.
:::

## Problems

:::write round proof | No freedom on a round ball
In the plane, or in any space with an inner product, let $p(x) = \|x\|$, and let $U$ be the line through a vector $e$ of length $1$, with $f(te) = t$. Show that for every $v$ there is only one possible value $F(v)$. Which one is it?
+++ hint
Take first a $v$ that is perpendicular to $e$. What is $\|te + v\| - t$ for large $t$?
+++
Let $v$ be perpendicular to $e$. For $t > 0$
$$\|te + v\| - t = \sqrt{t^2 + \|v\|^2} - t = \frac{\|v\|^2}{\sqrt{t^2 + \|v\|^2} + t} .$$
For $t \to \infty$ this tends to $0$, so $M \le 0$. For $-v$ the same calculation gives $m \ge 0$. Since $m \le M$, both are $0$.

A general $v$ is $\langle v, e\rangle e$ and a perpendicular part. So $F(v) = \langle v, e\rangle$. The equation $F = 1$ describes the points $v$ with $\langle v, e\rangle = 1$. So through each vector $e$ of length $1$ there is exactly one set of this kind, $F = 1$ for a linear $F$, that leaves the whole round ball on one side. In the plane it is a line, in the space of three dimensions a plane.
:::

:::write cone proof | Bounds below a slanted roof
Let $p(x) = 3x$ for $x \ge 0$ and $p(x) = -x$ for $x < 0$ on the line.

1. Show that $p$ is sublinear, and find all linear $F \le p$.
2. Let $p$ be any sublinear function on a real vector space. Show that $p(x)$ is the *largest* of the numbers $F(x)$ with $F$ linear and $F \le p$.
+++ hint
For the second part begin with $U = \{0\}$, and ask for the largest possible value at $x$.
+++
1. $p(x) = \max(3x, -x)$ for every $x$, since $3x \ge -x$ exactly for $x \ge 0$. A maximum of two linear functions is sublinear. $F(x) = cx$ with $cx \le p(x)$ means $c \le 3$ (from $x > 0$) and $c \ge -1$ (from $x < 0$).

2. No $F \le p$ shows more than $p(x)$ at $x$. Take $U = \{0\}$ and $f = 0$, which is allowed because $p(0) = 0$. For $v = x$ the upper end is $M = p(0 + x) - 0 = p(x)$. By the theorem on the freedom this value is reached by some $F$. So every sublinear function is a roof made of linear functions, and at every point one of them touches it.
:::

Take $p(x) = \|x\|$. If an honest measurement must show $0$ on the whole of $U$, [what is the most that it can show at a new point](/read/dev.ana.duality.distance.cart-in-one-second)?
