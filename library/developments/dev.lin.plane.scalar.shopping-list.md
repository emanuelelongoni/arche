---
id: dev.lin.plane.scalar.shopping-list
title: What does the scalar product measure?
status: draft
commission: the reading "what-scalar-product-measure" of the inquiry "tables" in docs/proposals/levels
mathematics: dev.lin.plane.scalar.shopping-list/mathematics.yaml
assumes: [dev.lin.plane.tables.letter-on-rubber]
raised: 2027-01-01
mathematics-changed: yes
---

A pound of apples costs $3$ coins and a pound of pears $2$. A basket with $x$ pounds of apples and $y$ pounds of pears costs
$$3x+2y .$$

Mark all baskets that cost $12$ on squared paper: $(4,0)$, $(2,3)$, $(0,6)$ and all between them. They lie on a line. The baskets for $18$ coins lie on a line parallel to it.

Now draw one more thing into the same picture, the arrow $(3,2)$. It is no basket. It is the list of the prices.

:::figure baskets
The baskets for $6$, $12$ and $18$ coins, and the arrow of the prices.
:::

:::write guess line
The arrow seems to stand at a right angle to the lines. Is this so because of the numbers $3$ and $2$, or would it be so with any prices? Say what you believe, and why.
:::

## Two goods for one price

Go from one basket to another that costs the same. Give back two pounds of apples, which are worth $6$ coins, and take three pounds of pears. You have made the step $(-2,3)$.

Now compare the step $(-2,3)$ with the arrow $(3,2)$. The two numbers have changed places, and one has got a minus sign. [This is a quarter turn.](/read/dev.set.complex.field.two-quarter-turns)

So the arrow stands at a right angle to the lines. And $3$ and $2$ have nothing to do with it: with the prices $a$ and $b$ the step $(-b,a)$ costs $-ab+ba=0$, whatever the prices are. (Only if both prices are $0$ there is no arrow and no line: then every basket costs nothing. From now on let $p$ not be $0$.)

:::recall guess
If you have named a reason, compare it: a quarter turn of the prices is a step that costs nothing.
:::

So a list of prices knows something about right angles. How much more does it know? Let us give the calculation a name. For two lists $p=(p_1,p_2)$ and $q=(q_1,q_2)$ the number
$$p\cdot q=p_1q_1+p_2q_2$$
is called their *scalar product*. It is an odd kind of product: two arrows go in, and a number comes out.

## The shadow

Take a basket $q$ and let it slide along its line of equal cost. The price does not change. So the price cannot depend on everything in $q$. *It depends only on the line on which $q$ lies.* Think of light that shines in the direction of these lines, so at a right angle to $p$. In this light every arrow $q$ throws a shadow on the line of $p$, and all baskets of the same cost have the same shadow.

Go shopping, and watch the prices of the baskets that you leave behind.

::live lin-plane/shadow

The number is the length of the shadow times the length of $p$. Here the length counts as negative if the shadow falls on the other side of $0$, away from $p$. Why is this so? Until now we know only that it *depends* on the shadow.

:::pause
Let the basket lie on the line of $p$ itself, so $q=tp$. What is $p\cdot q$? Where does the length of $p$ come in?
+++
$p\cdot tp=t(p_1^2+p_2^2)=t\,|p|^2$ by Pythagoras. The arrow $tp$ is its own shadow, and with its sign it has the length $t|p|$, for $t<0$ as well. So the number is $|p|$ times the signed length of the shadow.
:::

This is already the whole proof. Slide any basket $q$ along its line of equal cost until it reaches the line of $p$. The price stays the same, the shadow stays the same, and at the end the pause has told us what the price is.

Now let the basket keep its length, and change only its direction.

::live lin-plane/round

The curve is that of the cosine. If $q$ is not $0$ either and $\theta$ is the angle between the two arrows, the shadow of $q$ has the signed length $|q|\cos\theta$. So
$$p\cdot q=|p|\,|q|\cos\theta .$$

On the left are four numbers that anybody can multiply. On the right is an angle.

:::pause
What is the angle between the arrows $(3,1)$ and $(1,2)$?
+++
$p\cdot q=5$, $|p|=\sqrt{10}$ and $|q|=\sqrt5$. So $\cos\theta=\frac5{\sqrt{50}}=\frac1{\sqrt2}$, and the angle is exactly $45°$. [Complex numbers](/read/dev.set.complex.turn.three-squares) say the same: $(1+2i)(3-i)=5+5i$.
:::

::drills angles

## In space, and by distances

Our proof has used a quarter turn. In space there is not one line at a right angle to $p$, but a whole plane of them. A second way to right angles does not care about this.

:::write distances proof | Lengths are enough
For three coordinates let $p\cdot q=p_1q_1+p_2q_2+p_3q_3$. Show that
$$|p-q|^2=|p|^2+|q|^2-2\,p\cdot q .$$
What does this say for two arrows at a right angle?
+++ hint
In each coordinate $(p_k-q_k)^2=p_k^2+q_k^2-2p_kq_k$.
+++
By Pythagoras, used twice in space, $|p-q|^2=(p_1-q_1)^2+(p_2-q_2)^2+(p_3-q_3)^2$. Multiply out and sort: the squares give $|p|^2+|q|^2$, and the rest is $-2(p_1q_1+p_2q_2+p_3q_3)$.

Let neither arrow be $0$. If they lie on one line, so $q=tp$ with $t\ne0$, there is no right angle, and $p\cdot q=t|p|^2\ne0$. Otherwise $p$ and $q$ are two sides of a triangle, and $|p-q|$ is the length of the third. By the theorem of Pythagoras and its converse there is a right angle between $p$ and $q$ exactly if $|p-q|^2=|p|^2+|q|^2$. So exactly if $p\cdot q=0$.
:::

With this the shadow is saved as well. Let $f$ be the end of the shadow of $q$. Then $q=f+(q-f)$, and the second part is $0$ or stands at a right angle to $p$. So it costs nothing, and $p\cdot q=p\cdot f$, as in the plane.

The formula with the three lengths says even more. Whoever can measure lengths can find the scalar product *without any coordinates*:
$$p\cdot q=\tfrac12\left(|p|^2+|q|^2-|p-q|^2\right).$$
The sum $p_1q_1+p_2q_2+p_3q_3$ seemed to depend on the cross in which one writes the arrows down. It does not. [Whatever keeps distances and leaves $0$ in its place keeps it too](/read/dev.geo.motions.isometry.seven-trees).

## Twenty goods

A real shopping list has twenty lines, and so has the list of prices. The bill is $p_1q_1+\cdots+p_{20}q_{20}$. Nobody can see an arrow with twenty coordinates, nor the angle between two of them. But the numbers are there. Could we simply *define* the angle between two lists other than $0$ by $\cos\theta=\frac{p\cdot q}{|p||q|}$?

:::pause
There is a danger. What must be true of this fraction, so that there is such an angle?
+++
It must lie between $-1$ and $1$, as every cosine does. In the plane this is clear: on its way round the circle no basket cost more than the one in the direction of $p$, because a shadow is not longer than its arrow. With twenty coordinates there is no picture that says so. It needs a proof.
:::

Nothing new has to be invented. For lists of $n$ numbers we keep the sums that we know, $p\cdot q=p_1q_1+\cdots+p_nq_n$ and $|p|=\sqrt{p\cdot p}$, and one multiplies out as before. In the plane the shadow ended at $tp$ with $t\,|p|^2=p\cdot q$. We take the same $t$, and look at what is left of $q$ beside its shadow.

:::atom lin.plane.scalar | The scalar product measures a shadow
For $p=(p_1,\ldots,p_n)$ and $q=(q_1,\ldots,q_n)$ in $\mathbb R^n$ the *scalar product* is the number
$$p\cdot q=p_1q_1+\cdots+p_nq_n .$$
The length of $p$ is $|p|=\sqrt{p\cdot p}$. For $n=2$ and $n=3$ this is the length of the arrow, by the theorem of Pythagoras.

(a) $p\cdot q=q\cdot p$, $(p+p')\cdot q=p\cdot q+p'\cdot q$ and $(tp)\cdot q=t(p\cdot q)$ for real $t$.

(b) $|p-q|^2=|p|^2+|q|^2-2\,p\cdot q$. So $p\cdot q$ can be calculated from the three lengths $|p|$, $|q|$ and $|p-q|$.

(c) Let $n$ be $2$ or $3$ and $p\ne0$. The perpendicular from $q$ to the line through $0$ and $p$ meets it at $tp$ with $t=\frac{p\cdot q}{|p|^2}$. So $p\cdot q$ is the length of $p$ times the length of the shadow of $q$ on this line, where the shadow counts as negative if it points away from $p$. If $q\ne0$ too and $\theta$ is the angle between $p$ and $q$, then
$$p\cdot q=|p|\,|q|\cos\theta,$$
and $p\cdot q=0$ exactly if the angle is a right angle.

(d) For every $n$ we have $|p\cdot q|\le|p|\,|q|$, the *inequality of Cauchy and Schwarz*. Equality holds exactly if one of the two is a multiple of the other.

For $n>3$ the angle between two arrows other than $0$ is defined by $\cos\theta=\frac{p\cdot q}{|p||q|}$ and $0\le\theta\le\pi$. By (d) there is exactly one such $\theta$.
:::

:::write schwarz proof | No picture, only squares
Let $p$ and $q$ be lists of $n$ numbers, and $p\ne0$.

1. Multiply out $|q-tp|^2$.
2. Put $t=\frac{p\cdot q}{|p|^2}$. What is left?
3. A sum of squares is never negative. Conclude that $|p\cdot q|\le|p|\,|q|$.
+++ hint
In each place $(q_k-tp_k)^2=q_k^2-2t\,p_kq_k+t^2p_k^2$. Now add over all places.
+++
Adding over all places gives $|q-tp|^2=|q|^2-2t\,p\cdot q+t^2|p|^2$. With this $t$ it becomes
$$\begin{aligned}0\le|q-tp|^2&=|q|^2-2\,\frac{(p\cdot q)^2}{|p|^2}+\frac{(p\cdot q)^2}{|p|^2}\\&=|q|^2-\frac{(p\cdot q)^2}{|p|^2}.\end{aligned}$$
So $(p\cdot q)^2\le|p|^2|q|^2$. Equality holds only if $q-tp=0$, so if $q$ is a multiple of $p$. (For $p=0$ both sides are $0$.)
:::

Now one may speak of angles between lists of any length, if neither is $0$, and people do. Three friends have marked four films. From each mark we have subtracted [the average of that person's marks][^taste]:

| | film 1 | film 2 | film 3 | film 4 |
|---|---|---|---|---|
| Ada | $2$ | $-1$ | $1$ | $-2$ |
| Ben | $1$ | $-2$ | $2$ | $-1$ |
| Cleo | $-1$ | $2$ | $-2$ | $1$ |

:::pause
Calculate the cosine of the angle between Ada and Ben, and between Ben and Cleo. Ben has liked a new film very much. To whom would you recommend it?
+++
Every list has the length $\sqrt{4+1+1+4}=\sqrt{10}$. Ada and Ben have the product $2+2+2+2=8$, so the cosine is $0.8$ and the angle about $37°$. Ben and Cleo have the product $-10$ and the cosine $-1$. Their lists point in exactly opposite directions.

Recommend it to Ada, and warn Cleo.
:::

In statistics this cosine is called the *correlation* of two lists.

[^taste]: So somebody who gives the same mark to every film gets the list $(0,0,0,0)$. It has no direction, and it tells nothing about a taste.

::drills many-goods

## An equation is a wall

You have $12$ coins, but the basket $(5,4)$ costs $23$. Apples still cost $3$ and pears $2$.

:::pause
In the picture, [what is the shortest way][^wall] from $(5,4)$ to the line of the baskets for $12$ coins? In which direction does it go, and how long is it?
+++
It goes straight against the arrow $p=(3,2)$, for $p$ stands at a right angle to the line. Each unit of length in this direction lowers the price by $|p|=\sqrt{13}$, and the price must fall by $11$. So the way has the length $\frac{11}{\sqrt{13}}=3.05\ldots$
:::

This works for every $p\ne0$. The points $x$ with $p\cdot x=c$ form a line in the plane, and a plane in space, and $p$ stands upright on it. *So a linear equation describes a wall, and its coefficients are the arrow that stands at a right angle to the wall.* The distance of a point $q$ from the wall is $\frac{|p\cdot q-c|}{|p|}$, [for lists of any length][^nearest].

[^nearest]: For a point $x$ of the wall $|p\cdot q-c|=|p\cdot(q-x)|\le|p|\,|q-x|$ by Cauchy and Schwarz. So no point of the wall is nearer. And $x=q-\frac{p\cdot q-c}{|p|^2}\,p$ lies on the wall and has just this distance.

[^wall]: ![wall]
  The shortest way to the line runs along $p$, here against the arrow.

With this an old rule gets a second meaning. [In a product of two tables](/read/dev.lin.plane.product.mirror-then-turn) each entry is a row of the one times a column of the other, so it is a scalar product. A table measures an arrow with all its rows, one after the other. And a system of linear equations asks for a point that stands on several walls at once, if no row consists of zeros. (A row of zeros is no wall. It demands $0=c$, and this is true everywhere or nowhere.)

::drills walls

We have used only a few laws of the scalar product: the rules in (a), and that $q\cdot q$ is positive for every $q$ other than $0$. [So whatever obeys these laws has lengths and angles](/read/dev.lin.nearest.length.at-most-three), even if it is a space of functions. And the shadow on a line is the first case of [the shadow on a whole space](/read/dev.lin.nearest.shadow.stick-and-table).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- $p\cdot q$ is the length of $p$ times the length of the shadow of $q$ on the line of $p$, with a sign. So it is $|p||q|\cos\theta$ if neither is $0$.
- It is $0$ exactly if the arrows stand at a right angle, or one of them is $0$.
- It can be calculated from lengths alone, so it does not depend on the coordinate cross.
- $|p\cdot q|\le|p||q|$ holds for lists of any length. Because of this one may speak of angles between lists other than $0$ where nobody can see them.
- The coefficients of a linear equation, if they are not all $0$, are the arrow that stands upright on the line or plane of its solutions.
:::

## Problems

::problem x.lin.plane.cube

:::write heights proof | Three heights
Let $a,b,c,d$ be four points in the plane, in space, or lists of $n$ numbers.

1. Show that
$$\begin{aligned}(a-d)\cdot(b-c)&+(b-d)\cdot(c-a)\\&+(c-d)\cdot(a-b)=0 .\end{aligned}$$
2. Conclude that the three heights of a triangle pass through one point.
3. What does the equation say about a pyramid with four triangular sides?
+++ hint
For the second part let $d$ be the point where two of the heights meet. What does $(a-d)\cdot(b-c)=0$ mean?
+++
1. Multiply out. There are the products $a\cdot b$, $a\cdot c$, $b\cdot c$, $d\cdot a$, $d\cdot b$ and $d\cdot c$, and each of them occurs once with a plus and once with a minus. For instance $a\cdot b$ comes from the first term and $-b\cdot a$ from the second.

2. Stay in the plane of the triangle, also if the triangle lies in space. There the height from $a$ consists of the points $d$ with $(a-d)\cdot(b-c)=0$, because this says that $d=a$ or the line from $a$ to $d$ stands at a right angle to the side from $b$ to $c$. The heights from $a$ and $b$ are not parallel, since the sides to which they are perpendicular are not. So they meet in a point $d$. For this $d$ the first two terms are $0$. Hence the third one is $0$ too, and $d$ lies on the height from $c$.

3. Let $a,b,c,d$ be the corners of the pyramid. The three terms belong to the three pairs of edges that do not touch each other. If two of these pairs are at right angles, so is the third.
:::
