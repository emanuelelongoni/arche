---
id: dev.set.complex.roots.five-steps-home
title: Which numbers come back to 1?
status: draft
commission: the reading "which-numbers-come-back" of the inquiry "quarter-turns" in docs/proposals/levels
mathematics: dev.set.complex.roots.five-steps-home/mathematics.yaml
assumes: [dev.set.complex.turn.three-squares]
raised: 2027-01-01
mathematics-changed: yes
---

Take one step forward. Turn to the left by a fifth of a whole turn. Take one step again, turn again, and so on. After five steps [you are home][^walks].

Now turn by two fifths each time. After five steps you are home again, on quite another way.

[^walks]: ![walks]
  Five steps with a fifth of a turn after each, and five steps with two fifths.

:::write guess line
Turn by three eighths of a whole turn each time. After how many steps are you home for the first time? And if you turn by the angle of the number $3+4i$, which is $53.13010\ldots$ degrees, will you ever be home?
:::

## A walk made of powers

The first step is the arrow $1$. Let $u$ be the number of length $1$ with the angle by which one turns. Then the second step is the arrow $u$. [Multiplying adds angles](/read/dev.set.complex.turn.three-squares), so the third step is $u^2$, and so on. After $m$ steps one stands at
$$1+u+u^2+\dots+u^{m-1} .$$

One gets to the next corner by one more step at the end. But one can also add the new step at the *beginning*: turn the whole walk by the angle of $u$, and place the step $1$ before it. So from the corner $p$ one comes to the corner $1+up$.

This move is the same at every step. One writes it $z\mapsto uz+1$, read "$z$ goes to $uz+1$". Does it leave a point alone?

For $u=i$ one walks round a square. The point would satisfy $c=ic+1$, so $c=\frac1{1-i}=\frac12+\frac12i$, the middle of the square. For every $u\ne1$, $c=uc+1$ gives $c=\frac1{1-u}$. Measured from $c$ the move is [only a turn][^same]:
$$(uz+1)-c=u(z-c),\qquad\text{because }1-c=-uc .$$
So every corner keeps its distance from $c$: *all corners of the walk lie on one circle round $c$.*

[^same]: ![same-circle]
  Five steps, and the circle on which they end. [Every map $z\mapsto uz+b$ with $|u|=1$, $u\ne1$ is a turn](/read/dev.set.complex.turn.three-squares) by the angle of $u$.

:::write home proof | When is one home?
Let $|u|=1$ and $u\ne1$. Show that one is home after $m$ steps exactly if $u^m=1$.
+++ hint
Where does one begin, and what has happened to this point after $m$ steps?
+++
One begins at $0$, and $0$ is not the centre. After $m$ steps the point $0$ has been turned $m$ times by the angle of $u$ about $c$. It is back in its place exactly if this makes a number of whole turns, that is, if $u^m=1$.

One can calculate it, too. Let $s=1+u+\dots+u^{m-1}$. Then $us=s-1+u^m$, so $(1-u)s=1-u^m$. This is the formula for the sum of a geometric series.
:::

So if $u\ne1$, home is reached exactly when the *direction* of the first step comes back. (For $u=1$ one goes straight on, always in the same direction, and is never home.) A number of length $1$ whose angle is $\frac kn$ of a whole turn has the $m$-th power $1$ exactly if $m\cdot\frac kn$ is a whole number. (Here and below, $n$ and $m$ are positive whole numbers, $k$ is any whole number, and $\gcd(k,n)$ is the greatest common divisor of $k$ and $n$.)

:::pause
Now find the answer for three eighths. And in general: what is the smallest positive whole number $m$ such that $\frac{mk}n$ is a whole number?
+++
$\frac{3m}8$ is a whole number only if $8$ divides $m$, because $3$ and $8$ have no common divisor greater than $1$. So one needs eight steps, and meanwhile one has turned round three times.

In general one shortens the fraction first. If $d$ is the greatest common divisor of $k$ and $n$, then $\frac kn=\frac{k/d}{n/d}$, and one needs $\frac nd$ steps. With two sixths one is home after three. (If $n$ divides $k$, one never turns and goes straight on.)
:::

::live set-complex/walk

[Numbers $z$ with $z^n=1$][^names] are called *$n$-th roots of unity*. They all have length $1$, since $|z|^n=1$ and $|z|$ is not negative. So their angle is a multiple of an $n$-th of a whole turn. There are exactly $n$ of them, and for $n\ge3$ they are the corners of a regular polygon. If $\zeta$ (the Greek letter zeta) is the first corner after $1$, then the others are $\zeta^2,\zeta^3,\dots$

[^names]: With the same angles written as remainders, this is the calculation in [a cyclic group](/read/dev.grp.foundations.cyclic-by-counting.counts). The figures with $\frac kn$ of a turn are [star polygons](/read/dev.grp.portrait.star-polygons.every-second-corner).

## Never home

Now take the angle of $3+4i$, that is $u=\frac{3+4i}5$. The centre of this walk is $\frac1{1-u}=\frac12+i$. After $61$ steps one has turned by $61\cdot53.13010\ldots°$. This is nine whole turns and not quite one degree, and one stands [less than a fiftieth of a step][^fiftieth] from the beginning. On a drawing the walk is closed. Is one home? Or will it happen later?

One is home after $m$ steps exactly if $u^m=1$. As $u^m$ is $(3+4i)^m$ divided by $5^m$, this means $(3+4i)^m=5^m$. So whole numbers can decide.

:::write never proof | A remainder that stays
Calculate $(3+4i)^2$, and look at the remainders of the two parts on division by $5$. Then show that no power of $3+4i$ with a positive whole exponent $m$ is a real number.
+++ hint
$(3+4i)^2=-7+24i$. Which remainders have $-7$ and $24$?
+++
$-7=-10+3$ and $24=20+4$. The remainders are $3$ and $4$ again. And this goes on: if $x+yi$ has parts with the remainders $3$ and $4$, then
$$(x+yi)(3+4i)=(3x-4y)+(4x+3y)i$$
has parts with the remainders of $9-16=-7$ and $12+12=24$, so $3$ and $4$. So the imaginary part of every power with a positive whole exponent leaves the remainder $4$ on division by $5$. It is never $0$, and no power is real.
:::

So the walk never comes home, neither after $61$ steps nor after a million. The angle $53.13010\ldots°$ of the triangle with the sides $3$, $4$, $5$ is no fraction of a whole turn. [For which whole coordinates this happens](/read/dev.ring.gauss.directions.never-again) is known: for all except those on the two axes and the two diagonals.

:::recall guess
With three eighths of a turn one is home after eight steps. With the angle of $3+4i$ one is never home.
:::

But one comes *as near as one likes*. The circle has room only for finitely many corners that keep a given distance from each other. So two corners, after $j$ and after $k>j$ steps, lie closer together than this. Then one is just as close to home after $k-j$ steps.

::drills steps

[^fiftieth]: The circle has the radius $\left|\frac12+i\right|=\frac{\sqrt5}2$. One stands there at the end of an arc of less than one degree, and its length is less than $\frac{\sqrt5}2\cdot\frac\pi{180}<0.0196$. The straight way is shorter than the arc.

## The star round 0

Take a regular pentagon with the centre $0$, and add the arrows from $0$ to its five corners. The sum is $0$, because the walk comes home. But one can see it without a walk.

:::pause
Turn the whole star of the five arrows by a fifth of a whole turn. What happens to the star? What happens to the sum? What follows?
+++
The star is the same as before. Only the names of the arrows have changed. So the sum is the same as before. But the sum is an arrow that has been turned by a fifth of a turn together with the others. The only arrow that a turn leaves as it is is $0$. *(A whole turn leaves everything as it is. This is why the statement is wrong for $n=1$.)*
:::

Nothing was calculated. A turn about $0$ that only exchanges the arrows leaves their sum in its place, for the sum of the turned arrows is the turned sum. And if the turn leaves no arrow but $0$ in its place, the sum is $0$.

Laboratories need such sums every day. A centrifuge is a ring with places for tubes, and it turns very fast. It does not shake if the equal tubes in it are *balanced*: the arrows from the middle to the tubes have the sum $0$.

::live set-complex/centrifuge

:::write centrifuge proof | Twelve places
A centrifuge has twelve places at equal distances, like the hours on a clock. Can one balance five tubes? Seven? Which numbers from $1$ to $12$ are impossible?
+++ hint
Which two tubes are balanced, and which three? And if the loaded places are balanced, what about the empty ones?
+++
*Five:* a triangle at $12$, $4$ and $8$, and two opposite places, $1$ and $7$. Each of the two has the sum $0$, and so have both together.

*Seven:* all twelve arrows have the sum $0$. So the loaded places have the sum $0$ exactly if the empty ones have it. Exchange loaded and empty in the solution for five.

With opposite pairs one gets $2,4,6$, with a triangle $3$, by exchanging $8,9,10$, and $12$ is the full ring. *Only $1$ and $11$ are impossible.* One arrow alone does not have the sum $0$, and with eleven tubes the one empty place would have to have it.
:::

The question at the top is now answered: those numbers of length $1$ come back whose angle is a fraction of a whole turn. The rest of the page uses this to find all roots of a number, an exact cosine, and a real solution by a way through the plane.

## All roots of all numbers

Let $w$ be any number other than $0$. Which $z$ have $z^5=w$? The length of $z$ must be $\sqrt[5]{|w|}$. If $w$ has the angle $\varphi$, then $\frac\varphi5$ is a possible angle for $z$. But $w$ has also the angle $\varphi$ plus one whole turn, and a fifth of this is another direction. So there are five possibilities, and then they repeat.

:::figure five-roots
On the left the five solutions of $z^5=1$. On the right the five solutions of $z^5=w$ for another number $w$. The angle of $w$ is divided by five once, and then one goes on by fifths of a whole turn.
:::

:::atom set.complex.roots | Every number has all its roots
Let $n\ge1$, let $w\ne0$ have the angle $\varphi$, and let $\zeta$ be the number of length $1$ whose angle is an $n$-th of a whole turn.

(a) The equation $z^n=w$ has exactly $n$ solutions. If $z_0$ is the number with the length $\sqrt[n]{|w|}$ and the angle $\frac\varphi n$, they are $z_0,\zeta z_0,\dots,\zeta^{n-1}z_0$.

(b) The solutions of $z^n=1$ are $1,\zeta,\dots,\zeta^{n-1}$. For $n\ge2$ their sum is $0$.

(c) For every whole number $k$ the smallest positive whole number $m$ with $(\zeta^k)^m=1$ is $\frac n{\gcd(k,n)}$.

(d) For complex numbers $a\ne0$, $b$, $c$ the equation $az^2+bz+c=0$ has the solutions $\frac{-b\pm s}{2a}$, where $s$ is a number with $s^2=b^2-4ac$. There is always such an $s$.
:::

:::pause
Find both square roots of $3+4i$ and check them. Then solve $z^2-(4+i)z+(3+i)=0$.
+++
The length is $\sqrt5$, and half the angle belongs to $2+i$, for $(2+i)^2=3+4i$. The other root is $-2-i$.

In the equation $b^2-4ac=(4+i)^2-4(3+i)=15+8i-12-4i=3+4i$. So $s=2+i$, and the solutions are $\frac{4+i+2+i}2=3+i$ and $\frac{4+i-2-i}2=1$.
:::

On the line one had to ask first if there is a root. In the plane one asks only *which one* is meant. Here lies the reason why $\sqrt{\phantom x}$ is a dangerous sign for complex numbers: [no choice respects products](/read/dev.set.complex.field.two-quarter-turns).

::drills roots

## A fifth of a turn, exactly

What is the cosine of a fifth of a turn? A calculator says $0.309016\ldots$ The star tells it exactly. Let $\zeta$ be the first corner of the pentagon after $1$, so
$$1+\zeta+\zeta^2+\zeta^3+\zeta^4=0 .$$
[The corners $\zeta$ and $\zeta^4$ are mirror images][^pentagon] of each other, and so are $\zeta^2$ and $\zeta^3$.

[^pentagon]: ![pentagon]
  Each corner off the line has a mirror image. The two sums $x$ and $y$ lie on the line.

:::write golden proof | Two numbers that know each other
Put $x=\zeta+\zeta^4$ and $y=\zeta^2+\zeta^3$. Both are real. Find $x+y$ and $x\cdot y$, and from this $x$. What is the cosine of a fifth of a turn?
+++ hint
Multiply out $xy$ and use $\zeta^5=1$ to make the exponents small.
+++
The sum is $x+y=-1$. The product is
$$\begin{aligned}(\zeta+\zeta^4)(\zeta^2+\zeta^3)&=\zeta^3+\zeta^4+\zeta^6+\zeta^7\\&=\zeta^3+\zeta^4+\zeta+\zeta^2=-1 .\end{aligned}$$
So $x$ and $y$ are the solutions of $t^2+t-1=0$, and these are $\frac{-1\pm\sqrt5}2$. As $\zeta$ lies to the right of $0$, $x$ is positive. So
$$\cos\tfrac15\text{ turn}=\frac x2=\frac{\sqrt5-1}4 .$$
:::

Only a square root occurs. [This is why a pentagon can be drawn with ruler and compass](/read/dev.fld.draw.criterion.what-a-stroke-solves). [For seventeen corners](/read/dev.geo.constructions.seventeen.which-corners-belong-together) one groups the corners in the same way, several times.

## A real answer by an unreal way

Why did people begin to take these numbers seriously? Not because of $z^2=-1$. One can say that this has no solution, and be content. The reason was an equation that *has* one.

$x^3=15x+4$ is solved by $x=4$. In the 16th century there was a formula for such equations. Here it says
$$x=\sqrt[3]{2+11i}+\sqrt[3]{2-11i} ,$$
if one writes it with $i$. The solution lies on the line, but the formula leaves the line to reach it. Bombelli noticed in 1572 that $(2+i)^3=2+11i$. So one may take $2+i$ and $2-i$ as the cube roots, and their sum is $4$. (The two roots must belong together. If $u$ is the first one, the second is $\frac5u$, and this is the mirror image of $u$.)

And every number other than $0$ has *three* cube roots.

::problem x.set.complex.bombelli

Can one avoid the way through the plane? Let an equation of degree three with whole coefficients have three real solutions, none of them a whole number or a fraction. [Then none of them can be written with fractions, the four kinds of calculation and roots of real numbers that are real themselves.](/read/dev.fld.radical.real.no-shortcut) This is a theorem of its own. (With a cosine one can write them without leaving the line.)

The powers $1,\zeta,\zeta^2,\dots$ grow by the same factor at each step, as an amount of money with interest does. But they do not become larger, they turn. [What has growing to do with turning?](/read/dev.ana.exp.euler.imaginary-interest)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The equation $z^n=1$ has $n$ solutions, the powers of one number $\zeta$. For $n\ge3$ they are the corners of a regular polygon.
- Their sum is $0$ for $n\ge2$, because the star has a symmetry that leaves only $0$ in its place.
- If one really turns after each step, always by the same angle, all corners of the walk lie on one circle, because $z\mapsto uz+1$ is a turn for $u\ne1$.
- If $n$ does not divide $k$, a walk with turns by $\frac kn$ of a whole turn is home after $\frac n{\gcd(k,n)}$ steps. The direction of $3+4i$ never returns.
- Every number other than $0$ has exactly $n$ roots of order $n$. An angle can be divided by $n$ in $n$ ways, because whole turns do not show.
- $\cos72°=\frac{\sqrt5-1}4$, found by collecting mirror images.
:::

## Problems

::problem x.set.complex.chords
