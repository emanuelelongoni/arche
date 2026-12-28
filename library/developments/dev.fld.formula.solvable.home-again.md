---
id: dev.fld.formula.solvable.home-again
title: What if a formula may also use logarithms and integrals?
status: draft
commission: docs/commissions/no-formula/README.md, the reading "what-if-logarithms-allowed" of the inquiry "radicals" in docs/proposals/levels
checks: dev.fld.formula.solvable.home-again/checks/
mathematics: dev.fld.formula.solvable.home-again/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

Here are two equations of the fifth degree, each with a letter $t$ in it:

$$x^5 - 5x^3 + 5x + t = 0, \qquad x^5 - 5x + t = 0 .$$

The first has a solution that every pocket calculator can find:

$$x = 2\cos\Bigl(\tfrac15\arccos\bigl(-\tfrac t2\bigr)\Bigr) .$$

The reason is one line of trigonometry. For $x = 2\cos\theta$ the sum $x^5 - 5x^3 + 5x$ is $2\cos5\theta$. No fifth root was needed, only a cosine and its inverse.

The second equation looks simpler. Everybody has heard that root signs do not solve it. But why should one stop at root signs? There are the logarithm, the exponential function, the sine. There are integrals such as $\int e^{-t^2}dt$, which [cannot be written](/atom/fld.liouville.eg-gaussian) without an integral sign. Put them into each other, as often as you like. Somewhere among all these formulas there might be one that solves the second equation too.

:::write guess line
What do you think? And if there is none, how could one ever know that? Nobody can try all formulas.
:::

## Pull the coefficient

Do not look at a formula yet. Look at the five roots, and let $t$ move through the complex numbers. The roots move with it, and as long as they are all different, one can follow each of them.

Two roots meet only if the polynomial $x^5 - 5x + t$ and its slope $5x^4 - 5$ are $0$ for the same $x$. So $x^4 = 1$, and $t = 5x - x^5 = 4x$. This gives [four forbidden places][^crosses]: $4$, $4i$, $-4$ and $-4i$.

[^crosses]: ![crosses]
  The plane of $t$ with the four forbidden places. A loop leaves $0$, goes once round $4$, and comes back.

:::pause
Begin at $t = 0$. The roots are $0$ and the four numbers $\sqrt[4]5$, $i\sqrt[4]5$, $-\sqrt[4]5$, $-i\sqrt[4]5$. Now let $t$ grow from $0$ to $4$ through the real numbers. Which roots meet?
+++
On the real line $5x - x^5$ grows from $0$ to $4$ while $x$ goes from $0$ to $1$, and falls back to $0$ while $x$ goes from $1$ to $\sqrt[4]5$. So the middle root moves to the right and the right one to the left, and for $t = 4$ they meet at $1$.
:::

Shortly before the meeting go round $4$ on a small circle, and then back to $0$. Near the meeting point let $x = 1 + w$ and $t = 4 + s$. Then $s$ is about $-10w^2$, for the slope is $0$ there. So $w$ behaves like a square root of $s$. If $s$ goes once round $0$, then $w$ goes only half way round, and the two roots have changed places. The other three come back.

If one multiplies $t$ and $x$ by $i$, the equation stays the same. So the picture has a symmetry of order four, and a loop round $4i$ exchanges the middle root with the upper one, and so on. Four loops, four exchanges, each of them with the middle root.

::live fld-formula/pull

With these four exchanges one can produce every order of the five roots. For to exchange two outer roots, exchange the first with the middle one, then the second, then the first again.

:::atom fld.parameter.star | Every order
Let $t$ run through loops that begin and end at $0$ and avoid $4$, $4i$, $-4$ and $-4i$. Every permutation of the five roots of $x^5 - 5x + t$ is caused by such a loop.
:::

## The formula travels too

"After a loop $t$ is what it was, but the root is another one. So a root is no function of $t$, and there is no formula." This would be a very short proof.

:::pause
It is wrong. Why?
+++
The same can be said of $\sqrt t$. Carry $t = e^{i\theta}$ once round $0$. The root $e^{i\theta/2}$ begins at $1$ and ends at $-1$. A formula moves as well.
:::

So let both of them travel, the roots and the formula, along the same loop. First we must say what a formula is. We think of it as somebody works it out, line by line. We begin on a small disc of numbers $t$, so that every sign has a definite meaning there.

:::atom fld.formula.formula | A formula, line by line
A *formula* on a disc is a finite list of holomorphic functions. Each of them is one of these:

- a constant, or $t$;
- a sum, a difference, a product or a quotient of earlier lines, where the divisor is nowhere $0$;
- $\varphi(u)$ for an earlier line $u$, where $\varphi$ is holomorphic on the whole plane, such as $e^u$, $\sin u$ or $\cos u$;
- a root of an earlier line, a logarithm of an earlier line, or an integral of an earlier line.

It *gives* its last line.
:::

The [arc cosine][^arccos] is not in the list, because it can be written with the others. The same holds for $u^v = e^{v\ln u}$, for the tangent, and for all keys of a scientific calculator.

[^arccos]: Let $\cos w = v$. Then $e^{iw} = v + i\sin w$, so $w = -i\ln\bigl(v + i\sqrt{1 - v^2}\bigr)$, with a choice for the square root and one for the logarithm.

Now carry $t$ round a loop, and follow the lines from the first to the last. A constant and $t$ itself come back. If two lines come back, so does their sum, and their product. If $u$ comes back, so does $\sin u$. Only the lines of the last kind can change. There are always several roots of $u$, many logarithms and many integrals, and somebody has chosen one.

:::pause
Suppose that $u$ comes back along a loop. What can have happened to $\sqrt[m]u$, to $\ln u$, and to an integral of $u$?
+++
At the end there is again a root of the same function $u$, a logarithm of the same $u$, an integral of the same $u$. Two $m$th roots of $u$ differ by a constant factor $\omega$ with $\omega^m = 1$. Two logarithms differ by a constant, a whole multiple of $2\pi i$. Two integrals differ by a constant, which may be any number.
:::

So a loop does something very simple to such a line. It multiplies it by a constant, or it adds a constant. And such changes do not care about their order.

## Four pieces

Take two loops $\alpha$ and $\beta$. Run through $\alpha$, then $\beta$, then $\alpha$ backwards, then $\beta$ backwards. We write this trip as $\alpha\beta\bar\alpha\bar\beta$.

:::write step proof | Home again
Let $u$ be a line of a formula, and let $\alpha$ and $\beta$ both bring $u$ home. Let $v$ be a logarithm of $u$. Show that $\alpha\beta\bar\alpha\bar\beta$ brings $v$ home. Then do the same for a root and for an integral.
+++ hint
Along $\alpha$ the logarithm gains a constant $a$. What does it gain along $\bar\alpha$? Does it matter that it has already gained something along $\beta$?
+++
Along $\alpha$ the logarithm $v$ becomes $v + a$ with a constant $a$, and along $\beta$ it becomes $v + b$. If one carries $v + c$ with a constant $c$, one carries $v$, and the constant stands beside it. So along $\bar\alpha$ the function $v + a$ goes back to $v$, and any $v + c$ goes to $v + c - a$. [Along the four pieces][^pieces] one gets

$$v \to v + a \to v + a + b \to v + b \to v .$$

For an integral the same words hold. For a root put factors in the place of the summands:

$$v \to \omega v \to \omega\rho v \to \rho v \to v .$$
:::

[^pieces]: ![pieces]
  What a logarithm has gained after each piece of the trip. It does not matter how large the two steps are.

What do the same four pieces do to the roots of the equation? Number them: $1$ is the middle root, $2$ the right one, $3$ the upper one. Let $\alpha$ go round $4$ and $\beta$ round $4i$.

:::pause
Follow the three roots along $\alpha\beta\bar\alpha\bar\beta$. Remember that $\alpha$ exchanges what stands in the middle with what stands on the right, and $\beta$ what stands in the middle with what stands above.
+++
Root $1$ goes to the right, stays there, comes back to the middle, and goes up. Root $2$ goes to the middle, then up, and stays there, until the last piece brings it to the middle. Root $3$ waits, comes to the middle, goes to the right, and stays. So $1$ now stands where $3$ was, $3$ where $2$ was, and $2$ where $1$ was.
:::

This is the whole difference. For a line of a formula, two changes can be taken back in any order. For the roots they cannot. After four pieces the line is home, and three roots have moved.

So $x^5 - 5x + t = 0$ has no solution with only one layer of roots, logarithms or integrals, however many of them are added and multiplied. With two layers it is not so clear. If $u$ itself is not home after $\alpha$, then $\beta$ meets a different function.

## Layer upon layer

Take the formula with the four lines

$$\begin{aligned}A &= \sqrt{1 - \tfrac t4}, & B &= \ln\bigl(1 - \tfrac t{4i}\bigr),\\ C &= \int\frac{256}{256 - t^4}\,dt, & D &= \sqrt{1 - \tfrac A{\sqrt{1 - i}}} .\end{aligned}$$

It solves nothing. But the first three lines are one layer, and the last one has a root sign under its root sign.

::live fld-formula/pull show=formula

After four pieces $A$, $B$ and $C$ are home, and $D$ may be its own negative. For $D$ notices a loop round $4i$ only as long as $A$ has its first sign.

But now we know how to go on. Call the trip with four pieces $\kappa$. It brings the first layer home. Take a second trip $\lambda$ that also does so. Then $\kappa\lambda\bar\kappa\bar\lambda$ has sixteen pieces, and it brings the second layer home, for the same reason as before: the lines under the signs are home along $\kappa$ and along $\lambda$. And so on. One more layer costs a trip that is four times as long.

It remains to ask whether the roots of the equation can keep up. At each layer we need trips that still move them.

:::write forever proof | It never ends
Let $n$ be any number of layers. Show that for any three of the five roots there is a trip that brings $n$ layers home and moves these three in a circle, while the other two return.
+++ hint
Number the roots so that you want $1 \to 2 \to 3 \to 1$. You have two more roots, $4$ and $5$. Try one trip with $1 \to 4 \to 3 \to 1$ and one with $1 \to 5 \to 2 \to 1$.
+++
For $n = 0$ nothing has to be brought home, and every permutation of the roots is caused by a trip.

Suppose that it is true for $n$ layers. Then there is a trip $\kappa$ that brings $n$ layers home and moves $1 \to 4 \to 3 \to 1$, and a trip $\lambda$ that brings them home and moves $1 \to 5 \to 2 \to 1$. Now go along $\kappa\lambda\bar\kappa\bar\lambda$. This brings one more layer home. And the roots?

$$\begin{aligned}1 &\to 4 \to 4 \to 1 \to 2\\ 2 &\to 2 \to 1 \to 3 \to 3\\ 3 &\to 1 \to 5 \to 5 \to 1\\ 4 &\to 3 \to 3 \to 4 \to 4\\ 5 &\to 5 \to 2 \to 2 \to 5\end{aligned}$$

So $1 \to 2 \to 3 \to 1$, and $4$ and $5$ return. The numbers were given to the roots as we liked, so this works for any three of them.
:::

Here one needs five roots: three to move, and two to help. With only four roots the trick breaks down after three layers. With three roots it breaks down after two.

Now the theorem for our equation is close. Suppose that a formula gives a root $x$ on some small disc of numbers $t$. It has finitely many layers. Let the trips begin in this disc. This makes no difference for the roots, since one can go to $0$ first and come back at the end. Take a trip that brings all of them home and moves $x$ to another root. Along the whole trip the formula gives a root, for the equation $x^5 - 5x + t = 0$ is carried along with it. At the end the formula is what it was. So the root is what it was. But it has moved. This is a contradiction.

::drills travel

## Where one must not go

Something was passed over in silence. The formula was carried along every loop that we wanted. Can it be?

:::pause
What can stop a formula on its way?
+++
A divisor can become $0$. So can the expression under a root or under a logarithm. The other lines make no trouble, since a function like the sine is defined on the whole plane.
:::

In our example one can see these places: they are the four crosses. In general one cannot. Under a logarithm there may stand another logarithm, and it has infinitely many values. Each of them has zeros of its own. For [some short formulas][^dense] the places that some trip has to avoid lie in every disc of the plane, however small. Then one cannot cut them out and look at what is left.

[^dense]: Four logarithms and one square root are enough. [Here is such a formula](/atom/fld.formula.eg-dense). Along suitable loops the expression under its square root gains $a + b\sqrt2 + i(c + d\sqrt3)$, with any whole numbers $a, b, c, d$. These numbers come near every complex number.

But one can count them. There are only [countably many](/atom/ana.complex.countable-branches) discs with rational centre and radius, and a trip can be replaced by a chain of such discs. So a formula has only countably many continuations. Each line that is not $0$ everywhere has countably many zeros. So all forbidden places together are a countable set $E$, though perhaps one that lies everywhere.

:::write avoid proof | A way through the dust
Let $E$ be a countable set in the plane, and let $P$ and $Q$ be two points outside $E$. Show that there is a way from $P$ to $Q$ that avoids $E$ and stays as close to the segment as you like.
+++ hint
Look for very many ways of which no two have a point in common, except $P$ and $Q$.
+++
For a small number $s > 0$ let $R_s$ be the point at the distance $s$ from the middle of the segment, at a right angle to it and on its left side. Go from $P$ straight to $R_s$ and then straight to $Q$. For different $s$ [these ways][^fan] have only $P$ and $Q$ in common. So each point of $E$ lies on at most one of them. There are only countably many points in $E$, but uncountably many $s$, however small one wants them to be. So some way contains no point of $E$.
:::

[^fan]: ![fan]
  Ways from $P$ to $Q$. A point lies on at most one of them.

So a loop made of segments can be moved a little, corner by corner and side by side, until it avoids the whole of $E$. Its first point is chosen outside $E$ too. If the moves are small enough, the loop is never pulled over a cross, and so it causes [the same permutation](/atom/top.coverings.avoid-countable) of the roots. This is all that was missing.

:::atom fld.formula.critical-values | No formula
There is no disc in the plane, however small, and no formula on it, with roots, logarithms, integrals and functions that are holomorphic on the whole plane, that gives a root of $x^5 - 5x + t$ for all $t$ in the disc.

The same holds for $x^n - nx + t$ with $n \ge 5$, and for $p(x) - t$ with any polynomial $p$ of degree $n \ge 5$ that has $n - 1$ different values at the zeros of $p'$.
:::

:::recall guess
Nobody has tried all formulas. The proof does not look at what a formula says, only at how it can move. Every choice in it adds or multiplies, and adding and multiplying do not depend on the order.
:::

Askold Khovanskii, a student of Vladimir Arnold, found this theorem at the beginning of the 1970s. Arnold had shown in the same way, with loops and commutators, why root signs do not solve the equation.

:::pause
In 1858 Charles Hermite solved the equation of the fifth degree with elliptic modular functions. How can that be?
+++
These functions are holomorphic only on a half plane, and they cannot be continued beyond its edge. In our list $\varphi$ has to be holomorphic on the whole plane. So such a function may not be used.
:::

## Why the cosine was allowed

The equation $x^5 - 5x^3 + 5x + t = 0$ is of the fifth degree as well, and it has a formula. The proof must fail for it. Where?

:::pause
Two roots meet if $5x^4 - 15x^2 + 5 = 0$. With $x = 2\cos\theta$ this happens for $\sin5\theta = 0$ and $\sin\theta \ne 0$. Find the forbidden places $t$. How many roots does a loop round one of them move?
+++
$t = -2\cos5\theta$, and $\cos5\theta = \pm1$. So there are only two forbidden places, $2$ and $-2$, though there are four points at which roots meet. For each of the two values of $t$ two pairs of roots meet at the same time, and the fifth root is alone. So a loop round one of them exchanges two pairs at once.
:::

Put the five roots at the corners of a pentagon, in the order of their angles $\theta$, $\theta + \frac{2\pi}5$, and so on. Then the two loops act like two reflections of the pentagon. All trips together give only its ten symmetries, five rotations and five reflections. Four pieces $\alpha\beta\bar\alpha\bar\beta$ always give a rotation. And rotations can be done in any order, so after sixteen pieces nothing moves any more. Two layers are enough, and the formula has exactly two: the arc cosine is a logarithm with a square root under it.

So what decides is the group of all permutations that trips can cause. One forms commutators, then commutators of these, and so on. Either nothing is left in the end, and the group is called [solvable](/atom/grp.solvable.derived-series), or it goes on for ever.

:::atom fld.formula.solvable | Khovanskii's theorem
Let $F$ be a polynomial in $x$ with the leading coefficient $1$ whose other coefficients are rational functions of $t$. Suppose that it is irreducible. If on some disc a formula with roots, logarithms, integrals and functions that are holomorphic on the whole plane gives a root of $F$, then the group of the permutations that loops of $t$ cause is solvable.
:::

And if this group is solvable, one does not need the logarithm. For the permutations that loops cause are [exactly the symmetries](/atom/fld.formula.monodromy-galois) that Galois studied, over the field of the rational functions of $t$. If they form a solvable group, root signs suffice.

:::atom fld.formula.only-roots | No gain
If a root of such an equation has a formula with logarithms, exponentials, sines and integrals, then it has one with root signs alone.
:::

:::pause
Then the first equation must have a solution with root signs. Find it. Write $x = y + \frac1y$ in the place of $2\cos\theta$.
+++
$x^5 - 5x^3 + 5x = y^5 + \frac1{y^5}$. So with $w = y^5$ we need $w + \frac1w = -t$, a quadratic equation:

$$\begin{aligned}w &= -\tfrac t2 + \sqrt{\tfrac{t^2}4 - 1},\\ x &= \sqrt[5]w + \frac1{\sqrt[5]w} .\end{aligned}$$
:::

::drills forbids

## All equations, and a single one

If all five coefficients are free, a formula has a harder task, for it must solve more equations. So there is none either.

:::atom fld.formula.quintic | The general equation
Let $n \ge 5$. There is no formula in $a_1, \dots, a_n$ with the four operations, roots, logarithms and functions that are holomorphic on the whole plane that gives a root of

$$x^n + a_1x^{n-1} + \cdots + a_n$$

for all $a$ in some region of $\mathbb C^n$, or for all real $a$ in some region of $\mathbb R^n$.
:::

:::pause
Why does it follow for complex coefficients, if all lines are holomorphic on the region?
+++
For most choices of $a_1, \dots, a_n$ the polynomial has $n - 1$ different values at the zeros of its slope, because this holds for $x^n - nx$, and it only fails where a certain polynomial in the coefficients is $0$. Take such a point of the region. Leave the first $n - 1$ coefficients as they are, and let only the last one move in a small disc. Then the formula is a formula in one variable, and it solves $p(x) - t = 0$ on a disc, with $t$ in the place of $-a_n$. We have just seen that this is impossible.
:::

And one single equation, with numbers instead of letters? For $t = 12$ the equation $x^5 - 5x + 12 = 0$ can be solved even with root signs. The theorem speaks of all $t$ in a disc, and never of one $t$. Still it says something about single numbers, if one counts once more.

:::write single proof | Almost every number
Allow in a formula only rational constants and $t$, the four operations, roots, logarithms and the exponential function. Show: for all numbers $t$, except countably many, no root of $x^5 - 5x + t$ is a value of such a formula at $t$, whatever values one takes for its roots and logarithms.
+++ hint
How many such formulas are there? For one of them, how many numbers $t$ can there be for which it gives a root?
+++
There are only countably many such recipes, for each is a finite text. For each of them there are countably many discs with rational centre and radius, and on each disc countably many ways to choose the roots and logarithms. So there are countably many lists of functions.

Take one of them, with the last line $u$, on its disc. The function $u^5 - 5u + t$ is holomorphic, and by the theorem it is not $0$ everywhere on the disc. So it has only countably many zeros. All these zeros together form a countable set.

Now let $t$ be a number at which a recipe has a root of the equation as a value. Follow the recipe at $t$ with the same choices. As long as nothing that is a divisor, or stands under a root or logarithm, is $0$ at $t$, all lines are holomorphic on a small disc around $t$, and so on a rational disc that contains $t$. Then $t$ is in the countable set. A line that is $0$ on a whole disc can only stand under a root, and this root is $0$ too. There remain the numbers $t$ at which a line that is not $0$ everywhere on its disc is $0$. Again they are countably many.
:::

The real numbers are not countable. So there are real numbers $t$ for which no root of $x^5 - 5x + t$ can be written from $t$ and the rational numbers in this way. Sines and the number $\pi$ do not help, since $\sin u = \frac{e^{iu} - e^{-iu}}{2i}$ and $\pi = \frac{\ln(-1)}i$ for one value of the logarithm. In fact this is true for [almost all](/atom/fld.formula.single).

But which ones? Take $t = 1$. [By Galois's theorem](/atom/fld.galois.quintic) one can decide such cases for root signs, and $x^5 - 5x + 1 = 0$ is not solvable by them. For logarithms and exponentials of rational numbers the proof above says nothing about $t = 1$, because one number cannot be carried round a loop. Timothy Chow showed in 1999 that an open conjecture of Stephen Schanuel on exponentials would settle [the question][^chow]: then they would not help here either.

[^chow]: T. Chow, "What is a closed-form number?", *American Mathematical Monthly* 106 (1999), 440–448.

::drills single

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that something cannot be written, do not look at what formulas say. Look at how they move when a letter is carried round a loop.
- A root, a logarithm and an integral of a function that comes home change only by a factor or a summand. Such changes can be taken back in any order.
- Four pieces, there and there, back and back, bring one more layer home. Five roots can be moved by such trips for ever.
- A countable set can lie everywhere, and still there is a way around it.
- A theorem about all $t$ is no theorem about one $t$. Between the two one can sometimes count.
:::

Whatever can be written down can be differentiated and written down again. To undo is harder. The polynomial $5x - x^5$ is written in a moment, and its inverse function has no formula at all.

## Problems

:::write two-layers proof | The second loop meets another function
Near $t = 4$ let $u = \sqrt t$ with $u(4) = 2$, and $v = \ln(u - 1)$ with $v(4) = 0$. Let $\alpha$ be the circle round $0$ through $4$, run through once counterclockwise. Let $\beta$ go from $4$ straight to a point near $1$, once counterclockwise round $1$ on a small circle, and straight back.

1. What are $u$ and $v$ after $\alpha$? Give their values at $4$.
2. What are they after $\beta$?
3. Which of the two comes home along $\alpha\beta\bar\alpha\bar\beta$?
4. Find a trip that brings both home, along which $\alpha$ and $\beta$ are really used and which does not simply go back the way it came.
+++ hint
After $\alpha$ the function under the logarithm is $-\sqrt t - 1$. Is it ever $0$ on the way of $\beta$?
+++
1. On the circle $u = 2e^{i\theta/2}$, so $u$ ends at $-2$. The number $u - 1$ goes on a half circle round $-1$ from $1$ over $-1 + 2i$ to $-3$, through the upper half plane. So its logarithm ends at $\ln3 + \pi i$.
2. $\beta$ does not go round $0$, so $u$ comes home. Near $t = 1$ we have $u - 1 \approx \frac{t - 1}2$, so $u - 1$ goes once round $0$, and $v$ gains $2\pi i$.
3. $u$ comes home. After $\alpha$ we have to carry $\ln(-\sqrt t - 1)$ along $\beta$. Near $1$ the number $-\sqrt t - 1$ is near $-2$, so nothing happens. Then $\bar\alpha$ brings $v$ back to its beginning. The last piece $\bar\beta$ takes away $2\pi i$. So $v$ ends as $v - 2\pi i$.
4. $\alpha\alpha$ brings $u$ home, and $\beta$ does so too. So $\alpha\alpha\,\beta\,\bar\alpha\bar\alpha\,\bar\beta$ brings $v$ home, by the step with four pieces.
:::

:::write tower proof | A formula in disguise
Decide in each case whether there is a disc and a formula on it, with roots, logarithms, integrals and functions that are holomorphic on the whole plane, that gives a root.

1. $x^{10} - 5x^2 + t = 0$
2. $x^{10} - 5x^6 + 5x^2 + t = 0$
3. $x^5 + tx + t = 0$
+++ hint
In the first two, only $x^2$ occurs. In the third, solve for $t$, and count the places at which roots meet.
+++
1. No. If $u$ were such a formula, then $u^2$ would be one, and it would give a root of $y^5 - 5y + t$.
2. Yes. $x = \sqrt{2\cos\bigl(\frac15\arccos(-\frac t2)\bigr)}$, on a small disc on which the expression under the root is not $0$.
3. No. The equation says $t = -\frac{x^5}{x + 1}$. So each $x$ except $-1$ belongs to one $t$. Two roots meet only if the slope of $t$ is $0$ at one of them. This slope is $-\frac{x^4(4x + 5)}{(x + 1)^2}$. It is $0$ at $x = 0$, where $t = 0$, and at $x = -\frac54$, where the zero is simple and $t$ is $t_1 = -\frac{(-5/4)^5}{-1/4} = -\frac{3125}{256}$. Now join two roots for the same $t$ by a path of numbers $x$ that avoids $-1$ and all $x$ that belong to $0$ or to $t_1$. These are only finitely many points. Along the path $t$ runs through a loop on which no roots meet, and it carries the one root into the other. So loops can carry each root into each other one, and the equation is irreducible. For $t_1$ exactly two roots meet, and a small loop round $t_1$ exchanges them. A group of permutations of five things that can carry each into each other and that contains an exchange of two consists of all of them, since five is a prime number. It is not solvable.
:::
