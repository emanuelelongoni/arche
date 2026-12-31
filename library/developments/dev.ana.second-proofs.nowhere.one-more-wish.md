---
id: dev.ana.second-proofs.nowhere.one-more-wish
title: Can one find a thing by showing that most things are like it?
status: draft
commission: the reading "what-exists-because-most-things" of the inquiry "baire" in docs/proposals/levels
checks: dev.ana.second-proofs.nowhere.one-more-wish/checks/
mathematics: dev.ana.second-proofs.nowhere.one-more-wish/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Let $s(x)$ be the distance from $x$ to the nearest integer, where the negative integers count, too. Its graph is a zigzag with slopes $1$ and $-1$. Take it, add a zigzag that is twice as fine and half as high, then one that is finer and lower again, [and so on for ever][^stages]:

$$T(x) = s(x) + \tfrac12s(2x) + \tfrac14s(4x) + \tfrac18s(8x) + \cdots$$

[^stages]: ![stages]
  One zigzag, then the sum of two, of three, and of eight.

Look at the point $\frac13$. All the numbers $\frac13, \frac23, \frac43, \frac83, \dots$ have the distance $\frac13$ from the nearest integer. So $T(\frac13) = \frac13 + \frac16 + \frac1{12} + \cdots = \frac23$. Now measure slopes there. Take the chord of the graph over $[0, 1]$, then over the half that contains $\frac13$, which is $[0, \frac12]$, then over its half $[\frac14, \frac12]$, then over $[\frac14, \frac38]$, always the half with $\frac13$ in it. The slopes are $0, 1, 0, 1$, and this goes on for ever. They do not settle. The graph has no slope at $\frac13$.

It has none anywhere, as we shall see. But suppose that you need more. You would like a continuous function without a slope at any point that also takes *different values at different fractions*. $T$ will not do, since $T(\frac13) = T(\frac23)$. And when you have mended this, somebody has a third wish, and a fourth, and all the old ones must still hold.

:::write guess line
Must one begin anew for each wish? How would you go about it if the list of wishes had no end?
:::

## No slope anywhere

Take any $x$. Begin with an interval between two neighbouring integers that contains $x$, and halve it again and again, always keeping the half that contains $x$. (If there is a choice, take the interval on the right of $x$, at the beginning and at each step.) After $n$ halvings we have an interval $[a_n, b_n]$ of length $\frac1{2^n}$. What is the slope $D_n$ of the chord over it?

The later zigzags do not matter. The numbers $2^na_n$ and $2^nb_n$ are integers, so $s(2^kx)$ is $0$ at both ends for all $k \ge n$. And each of the first $n$ zigzags is straight over the whole interval, with slope $1$ or $-1$, because its corners lie among the points of division. So $D_n$ is a sum of $n$ signs. At the next step the first $n$ signs stay as they are, and one more is added:

$$D_{n+1} = D_n + 1 \quad\text{or}\quad D_{n+1} = D_n - 1 .$$

A sequence of numbers that moves by $1$ at each step does not converge. One can even say which sign comes: it is $+1$ if the next binary digit of $x$ after the point is $0$, and $-1$ if it is $1$. ([The digits][^digits] are those of the part of $x$ beyond the integer below it.) For $\frac13 = 0.010101\dots$ the signs alternate.

::live ana-second-proofs/chords

If $T$ had a slope at $x$, the slopes of these chords would have to tend to it. For [a chord over an interval that contains $x$][^both] is nearly parallel to the tangent when the interval is short. So $T$ has no derivative at any point, [and none on $[0, 1]$ alone][^ends].

[^digits]: Some numbers have two expansions, such as $\frac12 = 0.1000\dots = 0.0111\dots$ The rule to go to the right belongs to the one that ends in zeros.

[^ends]: On $[0, 1]$ the slope at an end is asked for from one side only. At $0$ the chords above lie on the right side. At $1$ take the chords from $1 - \frac1{2^n}$ to $1$. They have the slopes $-1, -2, -3, \dots$, which do not converge either.

[^both]: Let $a_n \le x \le b_n$. The slope over $[a_n, b_n]$ is an average of the slope from $a_n$ to $x$ and that from $x$ to $b_n$, weighted by the lengths. If both tend to $f'(x)$, so does their average. If $x$ is one of the ends, there is only one of them.

::drills digits

And $T$ is continuous. The zigzags after the first $n$ have together a height of at most $\frac1{2^{n}}$, so $T$ is a uniform limit of continuous functions.

:::atom ana.deriv.nowhere | A continuous function without slopes
Let $s(u)$ be the distance from $u$ to the nearest integer. The function $T(x) = \sum_{k \ge 0} \frac{s(2^kx)}{2^k}$ is continuous on the line and has a derivative at no point.
:::

## A trick, and its end

Now the second wish, different values at different fractions. If $x$ is a fraction, so is $T(x)$, because [the numbers $s(2^kx)$ repeat themselves][^repeat] from some place on. So take

$$T(x) + \sqrt2\,x .$$

If two fractions $x \ne y$ had the same value, then $\sqrt2 = \frac{T(y) - T(x)}{x - y}$ would be a fraction. And a slope does not appear by adding a straight line. Two wishes are granted.

[^repeat]: If $x = \frac pq$, then $s(2^kx)$ depends only on the remainder of $2^kp$ by $q$. There are finitely many remainders, and each determines the next. So from some place on they repeat with a period of $d$ steps, say. Put the terms $\frac{s(2^kx)}{2^k}$ from there on into blocks of $d$. The sum of each block is $\frac1{2^d}$ times that of the block before. So the blocks form a geometric series of fractions, and the terms before them are finitely many fractions.

The third wish: *no fraction shall have a value that is a fraction.* Now the trick fails at $0$. Add $\sqrt3$ as well, and [it is mended][^mended]. The fourth wish: *in no interval of positive length, however small, shall the function only rise or only fall.* (A function that stands still for a while may still be said to only rise, and to only fall.) Do we have this already? We do, but one has to look at the function again to see it. Any interval of positive length contains one of our halved intervals. Go on halving inside it. If one always takes the left half, the slope of the chord of $T$ grows by $1$ each time. If one always takes the right half, it falls by $1$ each time. The two straight lines add only $\sqrt2$ to every slope. So chords of both signs occur. And with each new wish one must look again, and with each repair one must check that all the old wishes have survived.

[^mended]: At $0$ the value is $\sqrt3$. Let $x \ne 0$ be a fraction. If $\sqrt2\,x + \sqrt3$ were a fraction, so would be its square $2x^2 + 3 + 2x\sqrt6$, and then $\sqrt6$. This is false. And the fraction $T(x)$ changes nothing in this.

It would be good to have a place where one can stand and see all functions at once.

## A function is a point

So look at them all. Let $C$ be the set of all continuous functions on $[0, 1]$, and let the distance of two of them be the greatest gap between their graphs. We know this space, and [it is complete][^sup]. Now a ball is [a ribbon][^ribbon]: all continuous functions that stay within $r$ of a given one.

[^sup]: The distance is $\max|f(x) - g(x)|$. A Cauchy sequence converges uniformly, and [a uniform limit of continuous functions is continuous](/atom/ana.contract.sup-norm).

[^ribbon]: ![ribbon]
  A ball in the space of functions. A smooth curve lies in it, and so does a zigzag.

In every ribbon there is a function without slopes. For near every continuous function there is [a polynomial $p$](/atom/ana.integral.weierstrass), and near $p$ there is $p + cT$ with a small $c \ne 0$. If this had a slope somewhere, so had $T$.

So functions without slopes are everywhere in the space. Are they therefore most of it?

:::pause no
Does "in every ball there is one" mean "most are so"?
+++
By no means. In every ball there is a polynomial, too, and a polynomial has slopes everywhere. Both kinds are everywhere, like the fractions and the other numbers on the line. To see which of them are most, one has to show that the others are *few*.
:::

In a complete space the word *few* has [an exact meaning][^few]. A set is *meagre* if it is contained in the union of countably many closed sets none of which contains a ball. And Baire's theorem says that such a union contains no ball either. Our task is therefore to pack all functions that have a slope somewhere, at one point at least, into countably many closed sets, none of which contains a ribbon.

[^few]: [Rooms inside rooms](/read/dev.top.most.baire.keep-some-room): countably many closed sets without a ball never fill a ball of a complete space. *Most* points have a property if the others form a meagre set.

## The exceptions are few

A function that has a slope at $x$ is not infinitely steep there. Seen from the point $x$, all chords have bounded slopes: near $x$ they are close to $f'(x)$, and farther away the values of $f$ are bounded. So let $F_n$ be the set of all $f$ in $C$ for which there is some point $x$ with

$$|f(y) - f(x)| \le n\,|y - x| \quad \text{for all } y \text{ in } [0, 1] .$$

Every function that has a slope somewhere lies in one of the sets $F_1, F_2, F_3, \dots$ We can say this in a picture. The function lies in $F_n$ if somewhere on its graph [a double cone with the slopes $n$ and $-n$][^cone] can be placed so that the graph does not leave it.

[^cone]: ![cone]
  Seen from the marked point, the whole graph lies in the shaded cone. Elsewhere it may be as steep as it likes.

**The set $F_n$ is closed.** Let $f_1, f_2, \dots$ be in $F_n$ and converge to $f$. Each $f_k$ has its point $x_k$. But the points may be different, and they may wander about.

:::pause
Why can they not run away? And what follows for $f$?
+++
They all lie in $[0, 1]$, so [a subsequence converges](/atom/ana.line.bolzano-weierstrass) to some $x$ in $[0, 1]$. Keep only this subsequence. Then $f_k(y) \to f(y)$, and also $f_k(x_k) \to f(x)$: the difference is at most $|f_k(x_k) - f(x_k)| + |f(x_k) - f(x)|$, where the first part is at most the distance of $f_k$ and $f$, and the second tends to $0$ because $f$ is continuous. So in the inequality for $f_k$ and $x_k$ one may pass to the limit, and it holds for $f$ and $x$. Hence $f$ is in $F_n$.
:::

**The set $F_n$ contains no ribbon.** Take any ribbon, around $f$ with the half width $r$. We look for a function in it that is steeper than $n$ near every point. First put a polynomial $p$ into the ribbon, at most $\frac r2$ away from $f$. Its slopes are bounded, by $L$ say. Then lay [a fine zigzag][^fine] over it:

$$g(x) = p(x) + r\,s(Kx) .$$

[^fine]: ![fine]
  In the picture $f$ is a polynomial itself, the straight line in the middle, and we take $p = f$. The teeth rise by $\frac r2$ above it. For the height of $r\,s(Kx)$ is at most $\frac r2$, whatever $K$ is. So $g$ stays in the ribbon with its edges. Take a slightly smaller $r$ to be strictly inside.

The zigzag has the slopes $rK$ and $-rK$. Every $x$ lies on one of its straight pieces, and for another $y$ on the same piece

$$|g(y) - g(x)| \ge (rK - L)\,|y - x| .$$

If $K$ is so large that $rK - L > n$, then no point $x$ is good enough for $g$. So $g$ is not in $F_n$.

::live ana-second-proofs/zigzag

That is all. The functions with a slope somewhere lie in $F_1 \cup F_2 \cup F_3 \cup \cdots$, and this is a meagre set.

:::atom ana.second-proofs.nowhere | Banach’s theorem
Let $C$ be the space of all continuous functions on $[0, 1]$ with the greatest gap as distance. The functions that have a derivative at one point of $[0, 1]$ at least lie in countably many closed sets, none of which contains a ball. So most $f$ in $C$ have a derivative at no point. In particular there is such a function in every ball.
:::

We have now proved in two ways that there is a continuous function without slopes.

::proofs named-or-most

:::note
*Nothing is shown to you.* The first proof puts a function on the table. The second does not point at any, and yet says more: whoever picks a function without looking has to be very unlucky to find a slope. But unlucky in which sense? Not in the sense of a chance, for no chance was defined here. There is also a proof by chance: with probability $1$ [a random path](/atom/prob.brownian.rough), the path of a Brownian motion, has a slope at no time.
:::

::drills few

## Any number of wishes

Now the wishes can be treated one at a time, and each only once. A wish is granted by most functions if those that fail it lie in countably many closed sets without a ribbon. And if this is so for each wish on a list, then it is so for all of them together, since countably many times countably many is countable. Nothing has to be checked again.

*Different values at different fractions.* For a single pair of fractions $p \ne q$ the functions with $f(p) = f(q)$ form a closed set, and it contains no ribbon, since a slight tilt $f(x) + cx$ changes the difference of the two values. There are countably many pairs. Granted.

*No value at a fraction is a fraction.* For a single pair of fractions the functions with $f(p) = q$ form a closed set, and moving $f$ up a little leads out of it. Granted.

*Neither only rising nor only falling on any interval of positive length.* If $f$ only rises on such an interval, then also on a smaller one that has fractions as its ends, and there are countably many of these. For a single one, $[p, q]$ with $p < q$, let us take the functions with $f(x) \le f(y)$ whenever $x < y$ in $[p, q]$. They form a closed set without a ribbon, and so do those with $f(x) \ge f(y)$. This is proved in the last of the problems below. Granted.

So most continuous functions have all these properties at once and no slope at any point, and in every ribbon there is one.

But one must learn to wish. *Different values at any two different points*: for each single pair of points this is as harmless as before.

:::pause
Is this wish granted by most functions?
+++
No. A continuous function that takes different values at any two points of an interval [must rise all the way or fall all the way](/read/dev.ana.cont.injective-monotone.first-arrivals), and we have just seen that most functions do neither. The single wishes are harmless, but there are more pairs of points than fit on a list, and for so many the theorem promises nothing.
:::

And yet "no slope at any point" is a wish for each point, too, and there are as many points as in the interval. It was granted because we could *pack the functions that fail it*, those with a slope somewhere, into countably many closed sets without a ribbon. This was the work of the last section. The points were allowed to wander, and the closed interval kept them in.

::drills wishes

:::recall guess
This was your guess. Compare:
:::

Whoever repairs one function wish by wish has to check that all the wishes hold in the end. For an endless list this is hard, since even a uniform limit can lose a wish that held at every stage: the constants $1, \frac12, \frac13, \dots$ are not $0$ at the point $0$, and their limit is. Nobody has to begin anew if each wish is granted by most functions and the wishes fit on a list. Then one function grants them all. What would you do with a wish for each point of the interval?

:::write whole-proof proof | Few functions have a slope
Let $F_n$ be the set of all continuous $f$ on $[0, 1]$ for which there is $x$ in $[0, 1]$ with $|f(y) - f(x)| \le n|y - x|$ for all $y$ in $[0, 1]$. Prove that each function with a derivative at one point at least lies in some $F_n$, that $F_n$ is closed, and that it contains no ball. You may use that near every continuous function there is a polynomial.
+++ hint
For the first part, treat $y$ near $x$ and $y$ far from $x$ separately.
+++ hint
For the last part, a zigzag may be low and steep at once.
+++
*Some $F_n$.* Let $f$ have the derivative $f'(x)$. For some $\delta > 0$ the slopes of the chords from $x$ to $y$ are at most $|f'(x)| + 1$ in absolute value if $0 < |y - x| < \delta$. If $|y - x| \ge \delta$, they are at most $\frac{2M}\delta$, where $M$ is the greatest value of $|f|$. Take $n$ larger than both.

*Closed.* Let $f_k \in F_n$ converge to $f$, with the points $x_k$. Pass to a subsequence with $x_k \to x$. Then $f_k(x_k) \to f(x)$, since $|f_k(x_k) - f(x)| \le \max|f_k - f| + |f(x_k) - f(x)|$. In $|f_k(y) - f_k(x_k)| \le n|y - x_k|$ let $k \to \infty$.

*No ball.* Let $f$ and $r > 0$ be given. Let $p$ be a polynomial with $|p - f| \le \frac r4$ everywhere, and $L$ a bound for $|p'|$ on $[0, 1]$. Choose a positive integer $K$ with $rK > L + n$, and let $g(x) = p(x) + r\,s(Kx)$ with $s$ the distance to the nearest integer. Then $|g - f| \le \frac r4 + \frac r2 < r$. Each $x$ lies on a piece of length $\frac1{2K}$ on which $r\,s(Kx)$ is straight with slope $\pm rK$. For another $y$ of the piece $|g(y) - g(x)| \ge (rK - L)|y - x|$. As $rK - L > n$, this is more than $n|y - x|$, so $g \notin F_n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a thing, one may look for a space in which it is a point, and show that the others are few.
- That there is one near every point says little about how many there are. Count the exceptions instead.
- In a complete space that is not empty, all the wishes on a list can be granted at once, and in every ball, if each of them excludes only a meagre set.
- If there is a wish for every point of an interval, try to pack all that fail one of them into countably many closed sets without a ball. A closed bounded interval helps, because a sequence of witnesses cannot run away.
- An example that one can see and a proof that most are so teach different things. Try to have both.
:::

## Problems

:::write steep-at-zero proof | At one single point
Show that for most continuous functions $f$ on $[0, 1]$ the chords from $0$ have slopes as large as one likes and also as small as one likes: for every $n$ there are $y$ and $z$ in $(0, 1]$ with $\frac{f(y) - f(0)}y > n$ and $\frac{f(z) - f(0)}z < -n$. Conclude that most $f$ take the value $f(0)$ infinitely often.
+++ hint
For fixed $n$, which functions have $\frac{f(y) - f(0)}y \le n$ for all $y$?
+++ hint
Near $0$ a function in a ribbon may do what it likes, for instance rise by $r$ on a very short interval.
+++
Let $A_n$ be the set of all $f$ with $f(y) - f(0) \le ny$ for all $y \in (0, 1]$. For each $y$ this is a closed condition, so $A_n$ is closed. It contains no ball: given $f$ and $r > 0$, choose $\delta \le 1$ with $|f(y) - f(0)| \le \frac r4$ for $y \le \delta$ and with $n\delta < \frac r4$. Let $h$ be the tent with $h(0) = 0$, height $\frac{3r}4$ at $\delta$ and slope down to $0$ as far as the interval allows. Then $g = f + h$ is in the ball, and $g(\delta) - g(0) \ge \frac{3r}4 - \frac r4 = \frac r2 > n\delta$. So $g \notin A_n$. The functions $-f$ with $f \in A_n$ form a closed set without a ball, too. So most functions lie in none of these countably many sets.

For such an $f$ there are chords from $0$ with slopes above $n$ for every $n$. As $f$ is bounded, their ends $y$ tend to $0$ when $n$ grows. The same holds for slopes below $-n$. So as near to $0$ as one likes there are points where $f$ is larger than $f(0)$ and points where it is smaller. Between two such points $f$ takes the value $f(0)$. So it does so infinitely often.
:::

:::write one-to-one proof | A function that names its points
On the plane consider the continuous maps $\gamma : [0, 1] \to \mathbb R^2$, that is, pairs of continuous functions, with the greatest distance $|\gamma(t) - \delta(t)|$ as distance. Show that for most of them $\gamma(p) \ne \gamma(q)$ for any two different fractions $p$ and $q$ in $[0, 1]$. Do most of them even take different values at *all* pairs of different points at once?
+++ hint
The first part goes as for functions. For the second, draw a curve that crosses itself, and move it a little.
+++
For a pair $p \ne q$ of fractions the curves with $\gamma(p) = \gamma(q)$ form a closed set. It contains no ball, since $\gamma(t) + (ct, 0)$ with a small $c \ne 0$ has different values at $p$ and $q$. The space is complete, as for functions, and there are countably many pairs.

For any single pair of different points the same tilt works. But for all pairs at once it is false. There is a whole ball of curves with double points. Take a curve that first runs along the $x$-axis from $(-2, 0)$ to $(2, 0)$ and later along the $y$-axis from $(0, -2)$ to $(0, 2)$. Every curve closer than $\frac12$ to it still has a double point. For let $\alpha(s)$ and $\beta(t)$ be its two parts, with $s$ and $t$ from $-1$ to $1$, and suppose that they never meet. Then the larger of the two numbers $|\alpha_1(s) - \beta_1(t)|$ and $|\alpha_2(s) - \beta_2(t)|$ is always positive. Call it $N$, and let

$$F(s, t) = \Bigl(\frac{\beta_1(t) - \alpha_1(s)}N, \frac{\alpha_2(s) - \beta_2(t)}N\Bigr) .$$

This is a continuous map of the square into its rim. By [Brouwer's theorem](/atom/top.loops.brouwer) it has a fixed point, and this lies on the rim. But for $s = -1$ the first coordinate of $F$ is positive, and for $s = 1$ it is negative. For $t = -1$ the second is positive, and for $t = 1$ negative. So no point of the rim is fixed. Hence a whole ball consists of curves with double points. In a space of three dimensions a small push would separate the two parts.
:::

::problem x.top.most.monotone
