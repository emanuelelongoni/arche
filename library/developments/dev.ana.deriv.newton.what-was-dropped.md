---
id: dev.ana.deriv.newton.what-was-dropped
title: How does Newton’s method find a root?
status: draft
commission: the reading "how-newton-s-method-find" of the inquiry "contraction" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.deriv.newton.what-was-dropped/checks/
mathematics: dev.ana.deriv.newton.what-was-dropped/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You want a square whose area is $2$. How long is its side? You may add, subtract, multiply and divide, and nothing else.

Begin with a square of side $1$. One unit of area is missing. Cut it into two strips of length $1$ and width $\tfrac12$, and [lay them along two sides][^corner]. Now all the area is there, and the figure is a square of side $\tfrac32$, but for one corner. Fill the corner too. The area is now $\tfrac94$. It is too large by $\tfrac14$, and that is the corner.

[^corner]: ![corner]
  The square of side $1$, two strips that hold the missing area, and the corner that nobody asked for.

:::write guess line
Now $\tfrac14$ is too much. Take away two strips from the sides of the square, of length $\tfrac32$ and together of area $\tfrac14$. Each has the width $\tfrac1{12}$. By how much will the area be wrong now? Make a sketch, and guess.
:::

What remains is a square of side $\tfrac{17}{12}$, but [the two strips overlap in a corner][^cut], which can be taken away only once. So the area is still too large, by the area of this corner: $\tfrac1{144}$.

[^cut]: ![cut]
  Two strips are taken away, and they share a corner. (The strips are drawn wider than they are.)

Do it once more: the side is $\tfrac{577}{408}$, and the area is too large by $\tfrac1{408^2}$, which is about $0.000006$. The next side is wrong by less than $0.000000000002$. How does this happen?

## What was dropped is what remains

Let the side be $x$, and let the strips have the width $h$. (If something must be taken away, $h$ is negative.) The new area is

$$(x + h)^2 = x^2 + 2xh + h^2 .$$

We would like this to be $2$. But to solve this quadratic equation one needs the very root that we are looking for. So drop $h^2$. What is left, $x^2 + 2xh = 2$, asks for one division:

$$h = \frac{2 - x^2}{2x}, \qquad x + h = \tfrac12\left(x + \tfrac2x\right).$$

And what is the error? The first two terms now make exactly $2$. So the new area is $2 + h^2$. *What we dropped is what remains.* The step goes wrong by the square of the correction, and if the correction is small, its square is much smaller.

:::note
*The mean of two sides.* A rectangle of area $2$ with one side $x$ has the other side $\tfrac2x$. If one is too long, the other is too short. The step takes their mean.
:::

Call the sequence of sides a *walk*. You know [another reason why this walk arrives][^contraction]: between $1$ and $2$ the step is a contraction with the factor $\tfrac12$. But that promises only that the error is halved each time. Halving gives three more decimal places in ten steps. Here each step about doubles the number of places that are right.

[^contraction]: If a step shortens all distances by one factor $q < 1$, and nothing is missing from the space, [repeating it leads to its fixed point](/read/dev.ana.contract.banach.repeating-a-step). That $q = \tfrac12$ will do for the real numbers from $1$ to $2$ is shown in [the square root of two](/atom/ana.contract.eg-square-root).

::drills corner

## Another start

Nobody has forced us to begin at $1$. Begin at $3$. The area is $9$, which is far too much. The next sides are $\tfrac{11}6$, then $\tfrac{193}{132}$. Let us put the two walks side by side, and write down by how much the area is wrong.

| from $1$ | area minus $2$ | from $3$ | area minus $2$ |
|---|---|---|---|
| $1$ | $-1$ | $3$ | $7$ |
| $\frac32$ | $\frac1{2^2}$ | $\frac{11}6$ | $\frac{49}{6^2}$ |
| $\frac{17}{12}$ | $\frac1{12^2}$ | $\frac{193}{132}$ | $\frac{2401}{132^2}$ |
| $\frac{577}{408}$ | $\frac1{408^2}$ | $\frac{72097}{50952}$ | $\frac{5764801}{50952^2}$ |

:::pause
Look at the numerators in the last column. What are they, and why?
+++
They are $7$, $7^2$, $7^4$ and $7^8$. Each is the square of the one before.

Write the side as $\frac ab$. The next one is $\frac{a^2 + 2b^2}{2ab}$, and
$$(a^2 + 2b^2)^2 - 2\,(2ab)^2 = (a^2 - 2b^2)^2 .$$
So the area is wrong by $\frac{a^2 - 2b^2}{b^2}$, and a step squares the numerator, if nothing is cancelled.
:::

Among the real numbers this explains the first walk well: from the first step on the numerator is $1$, and the denominators grow. The second walk goes to $\sqrt2 = 1.41421\dots$ too. But its numerators grow as well. Is that not a pity?

It depends on what you call small. Let us say that a whole number is small if [it can be divided by $7$ many times][^seven]. Then $7, 7^2, 7^4, 7^8$ is a sequence that goes to $0$, and very fast. The denominators do not spoil this, because [$7$ never divides them][^prime]. So in this sense, too, the second walk solves $x^2 = 2$ better and better. The first walk does not: a numerator $1$ is never divisible by $7$.

[^seven]: With $2$ in the place of $7$ this is [the halving distance](/read/dev.ana.near.limits.distances-alone), for which $1 + 2 + 4 + \cdots = -1$. You need not have read about it.

To see where the second walk goes, calculate modulo powers of $7$, that is, with remainders. Modulo $49$ one can [divide by $6$][^inverse], for $6 \cdot 41 = 246 = 5 \cdot 49 + 1$. So $\tfrac{11}6$ becomes $11 \cdot 41 = 451$, which leaves the remainder $10$. In the same way $\tfrac{193}{132}$ becomes $2166$ modulo $7^4$. And look:

$$\begin{aligned}3^2 &= 2 + 7, \\ 10^2 &= 2 + 2 \cdot 7^2, \\ 2166^2 &= 2 + 1954 \cdot 7^4 .\end{aligned}$$

[^inverse]: Modulo $7^n$ one can divide by every whole number $b$ that $7$ does not divide: then [$bu + 7^nv = 1$ has a solution in whole numbers](/read/dev.nt.division.linear-equation.reached-from-two), and $u$ does the work of $\tfrac1b$.

[^prime]: If $7$ divides $a^2 - 2b^2$ but not $b$, it does not divide $a$ either, and so not the next denominator $2ab$.

There is no whole number whose square is $2$. But there are whole numbers whose squares agree with $2$ up to as high a power of $7$ as you like, and the walk finds them. *The same fractions solve $x^2 = 2$ better and better in two senses at once*, among the real numbers and modulo powers of $7$.

::drills seven

::live ana-deriv/two-senses

## Follow the tangent

Was $x^2 = 2$ special? Take any polynomial $f$ and look for a zero. Put $x + h$ in the place of $x$ and expand. There are terms without $h$, terms with $h$ to the first power, and all others contain $h^2$:

$$f(x + h) = f(x) + f'(x)\,h + r\,h^2 .$$

The number that multiplies $h$ is [the derivative $f'(x)$][^expand]. The $r$ is some polynomial in $x$ and $h$. If the coefficients of $f$ are whole numbers, so are those of $r$. Everything on this page comes from this one line.

[^expand]: For $f(x) = x^3$: $(x + h)^3 = x^3 + 3x^2\,h + (3x + h)\,h^2$. For every power, $(x + h)^n = x^n + nx^{n-1}\,h + \cdots$, where the dots all contain $h^2$. Among the real numbers, divide by a small $h$, and you see that $f'(x)$ is the slope.

Do what we did before. Drop $r\,h^2$, and solve the rest. If $f'(x) \ne 0$, this takes one division:

$$h = -\frac{f(x)}{f'(x)}, \qquad x' = x - \frac{f(x)}{f'(x)} .$$

(Here $x'$ is the next point, and $f'$ is the derivative.) For real numbers this means: replace the curve by its tangent, and [go where the tangent is zero][^tangent]. This is *Newton's method*. And again what we dropped is what remains: $f(x') = r\,h^2$.

[^tangent]: ![tangent]
  The curve, its tangent at $x$, and the next point $x'$. The short upright line, the gap between curve and tangent at $x'$, is $r\,h^2$.

That is the error of the value. How far are we from the zero itself? Let $z$ be a zero, and choose $h = z - x$ this time, the step that we *should* have made. It has its own $r$, and $0 = f(x) + f'(x)(z - x) + r\,(z - x)^2$. Divide by $f'(x)$, and $x'$ appears:

$$x' - z = \frac{r}{f'(x)}\,(x - z)^2 .$$

So the distance from $z$ is squared as well, and multiplied by the size of $\frac r{f'(x)}$. What can go wrong? This factor may be large, and where $f'(x) = 0$ there is no step at all.

:::pause
Let $f(x) = x^3 - 2x + 2$. Start at $0$ and make two steps.
+++
$f(0) = 2$ and $f'(0) = -2$, so $0$ goes to $1$. And $f(1) = 1$ and $f'(1) = 1$, so $1$ goes to $0$. The walk goes to and fro for ever. There is a zero, near $-1.77$, and the walk never hears of it.
:::

::live ana-deriv/tangents

## Near enough

So among the real numbers one must start near enough. How near? Suppose that $f'(z) \ne 0$. Then close to $z$ the slope $f'(x)$ stays away from $0$ and $r$ stays bounded. So there are a distance $\delta > 0$ and a number $K > 0$ such that, whenever $|x - z| \le \delta$,

$$\begin{aligned}|x' - z| &\le K\,|x - z|^2 \\ &= \bigl(K\,|x - z|\bigr) \cdot |x - z| .\end{aligned}$$

Read the last line as "factor times distance". For a contraction the factor is the same at each step. Here it is $K$ times the distance, so it shrinks together with the distance. We must only see to it that it is less than $1$ at the beginning. If $|x - z|$ is at most $\delta$ and at most $\tfrac1{2K}$, the factor is at most $\tfrac12$. The next point is no farther from $z$, so both conditions hold again, and so on.

:::atom ana.deriv.newton | Near a simple zero
Let $f$ be a real function on an open interval, with a continuous second derivative. Let $f(z) = 0$ and $f'(z) \ne 0$. Then there are $\delta > 0$ and $K > 0$ such that from every start $x_0$ with $|x_0 - z| \le \delta$ all steps of Newton's method are defined, $x_k \to z$, and

$$|x_{k+1} - z| \le K\,|x_k - z|^2 .$$
:::

(We have proved it for polynomials. For other functions $r$ is $\tfrac12f''$ at some point between $x$ and $x + h$, by [Taylor's theorem](/atom/ana.deriv.taylor).)

::drills tangent

And modulo powers of a prime $p$? Let the coefficients of $f$ be whole numbers, let $n \ge 1$, and suppose that $f(c)$ is divisible by $p^n$. Then for whole $h$ the $r$ is a whole number, and it cannot do any harm: if $h$ is divisible by $p^n$, then $r\,h^2$ is divisible by $p^{2n}$. No constant $K$ is needed. But we must divide by $f'(c)$, so let us suppose that $p$ does not divide it.

Let $u$ be a whole number with $u\,f'(c) \equiv 1 \pmod{p^{2n}}$, and take $h = -u\,f(c)$. This is divisible by $p^n$, and

$$f(c) + f'(c)\,h = f(c)\,\bigl(1 - u\,f'(c)\bigr)$$

:::aloud
$u\,f'(c) \equiv 1 \pmod{p^{2n}}$ | u times f prime of c is congruent to one, modulo p to the two n
:::

is divisible by $p^{2n}$. So $f(c + h)$ is, too. Since $p$ divides $h$, the slopes $f'(c + h)$ and $f'(c)$ leave the same remainder modulo $p$. So the next step can be made as well.

From $p$ one gets to $p^2$, $p^4$, $p^8$ and so on, beyond every power. Could two walks from the same remainder part? Let $c$ and $c + h$ both be solutions modulo $p^n$, where $p$ divides $h$. Then $p^n$ divides

$$f(c + h) - f(c) = h\,\bigl(f'(c) + r\,h\bigr) ,$$

and $p$ does not divide the bracket, because it divides $r\,h$ but not $f'(c)$. So $p^n$ divides $h$, and the two solutions are the same modulo $p^n$.

:::atom nt.padic.simple-root | One root modulo p, one modulo every power
Let $f$ be a polynomial with whole coefficients, $p$ a prime, and $a$ a whole number such that $p$ divides $f(a)$ but not $f'(a)$. Then for every $n \ge 1$ there is, modulo $p^n$, exactly one solution of $f(x) \equiv 0$ that leaves the same remainder as $a$ modulo $p$.
:::

:::note
![nest]
*One power at a time.* One can also go up from $p^n$ to $p^{n+1}$. Then the slope $f'(a)$ modulo $p$ serves for all steps, and a linear equation modulo $p$ tells [which of $p$ continuations is right](/atom/nt.padic.simple-root.proof-one-digit-at-a-time). For $x^2 = 2$ the path begins $3$, $10$, $108$.
:::

Among the real numbers "near enough" was a matter of constants that one has to find. Here one test is enough: is $a$ a root modulo $p$, with a slope that is not $0$ modulo $p$? (If the slope is $0$, the test does not decide.)

::drills lift

## Which root?

There are two numbers with the square $2$. Start at $x$: to which of them does the walk go? The formula can tell. Let $f(x) = (x - a)(x - b)$ with $a \ne b$. Here $r = 1$, and the formula for the distance from a zero holds for both zeros, wherever a step can be made:

$$x' - a = \frac{(x - a)^2}{f'(x)}, \qquad x' - b = \frac{(x - b)^2}{f'(x)} .$$

:::pause
Nothing here is an estimate. How can you get rid of $f'(x)$?
+++
If $x \ne b$, divide one by the other:
$$\frac{x' - a}{x' - b} = \left(\frac{x - a}{x - b}\right)^2 .$$
:::

So do not follow $x$. Follow $w = \frac{x - a}{x - b}$. (From $b$ itself the walk does not move.) In this coordinate one step of Newton's method is $w \mapsto w^2$, and $w = 0$ is the zero $a$. The only point from which no step can be made is the midpoint, and there $w = -1$. After $n$ steps we have $w^{2^n}$. If $|w| < 1$, this goes to $0$. If $|w| > 1$, it grows beyond every bound, and the walk goes to $b$. But $|w| < 1$ says that $x$ is nearer to $a$ than to $b$.

No order of the numbers was used, only their size. So it is true [for complex numbers][^complex] as well, and there it is a statement about the plane.

[^complex]: ![halves]
  Two walks, from the two rings. Each goes to the zero that is nearer to its start. The grey line is equally far from both.

:::atom ana.complex-dynamics.newton | The nearer zero wins
Let $a \ne b$ be complex numbers, and make the steps of Newton's method for $(z - a)(z - b)$. If the start is nearer to $a$ than to $b$, the walk goes to $a$. If it is nearer to $b$, it goes to $b$. If it is equally far from both, the walk stays on the line in the middle and has no limit, or it reaches the point halfway between $a$ and $b$, where the slope is $0$ and no step can be made.
:::

:::aloud
$w \mapsto w^2$ | w goes to w squared
:::

On the line in the middle $|w| = 1$, and squaring $w$ doubles its angle. Such a walk has no limit. For the step would leave a limit alone, and only the angle $0$ is its own double, but $w = 1$ belongs to no point. You see this if you look for a zero of $x^2 + 1$ among the real numbers. The walk $x' = \tfrac12\left(x - \tfrac1x\right)$ wanders about among the real numbers, unless it comes to $0$ and breaks off. And the real line is just the line in the middle between $i$ and $-i$.

:::note
![three]
*And three roots?* For $z^3 = 1$ each start has the tone of the root (a dot) to which the calculation led. The nearer root does not always win: from $-0.1$, which is nearer to the other two, the walk goes to $1$.
:::

::drills which

::live ana-deriv/nearer

## Three proofs from one line

::proofs one-line

All three begin in the same way: drop $r\,h^2$, and what you dropped remains. After that each asks one question about the factor $\frac r{f'(x)}$. Is it bounded? Is it free of $p$ in the denominator? Can one get rid of it? That the walk arrives has the same reason in all three: a number that is squared again and again goes to $0$, if it is small at the beginning. In the first and the last proof *small* means less than $1$, and in the second it means divisible by $p$.

:::recall guess
This was your guess at the beginning. Can you now say, for every polynomial, by how much the value is wrong after a step?
:::

:::note
*Nothing in front of you.* You need the line with $r$ only once. It turns the condition on $h$ into a linear one.
:::

:::write whole-proof proof | From $p^n$ to $p^{2n}$, with nothing in front of you
Let $f$ be a polynomial with whole coefficients, $p$ a prime and $n \ge 1$. Let $f(c)$ be divisible by $p^n$, and let $f'(c)$ not be divisible by $p$. Prove that among the numbers $c + h$ with $h$ divisible by $p^n$ there is, modulo $p^{2n}$, exactly one for which $f(c + h)$ is divisible by $p^{2n}$.
+++ hint
For such $h$, what is left of $f(c + h)$ modulo $p^{2n}$?
+++
For every $h$ we have $f(c + h) = f(c) + f'(c)\,h + r\,h^2$ with a whole number $r$. If $p^n$ divides $h$, then $p^{2n}$ divides $r\,h^2$. So the condition is
$$f'(c)\,h \equiv -f(c) \pmod{p^{2n}} .$$
Since $p$ does not divide $f'(c)$, there is $u$ with $u\,f'(c) \equiv 1 \pmod{p^{2n}}$. Multiplying by $u$ turns the condition into $h \equiv -u\,f(c)$, and multiplying by $f'(c)$ leads back. So there is exactly one such $h$ modulo $p^{2n}$, and it is divisible by $p^n$, since $f(c)$ is.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If an equation is too hard, drop the part that is hard, and solve the rest.
- Then look at what you dropped. It is the error. If it contains a square, the slope at the zero is not $0$ and you begin near enough, then repeating helps enormously.
- You may choose what *small* means. A calculation can be right in several senses at once.
- If a formula holds for two things, divide one by the other, and see what disappears.
:::

## Problems

:::write no-division proof | Dividing without dividing
How does one find $\tfrac1a$ if one may only add, subtract and multiply? Try $x' = x\,(2 - ax)$, and compare $1 - ax'$ with $1 - ax$. For which real starts does the walk go to $\tfrac1a$, if $a \ne 0$ is real? Begin with $x = 5$ for $a = 3$. Which remainder modulo $7^2$ do you get after one step, and which modulo $7^4$ after two?
+++ hint
Let $e = 1 - ax$. Then $2 - ax = 1 + e$.
+++
Let $e = 1 - ax$. Then $ax' = ax\,(2 - ax) = (1 - e)(1 + e) = 1 - e^2$. So $1 - ax' = e^2$: the error is squared. Among the real numbers the walk goes to $\tfrac1a$ exactly if $|1 - ax| < 1$. For $|e| \ge 1$ the numbers $e, e^2, e^4, \dots$ do not go to $0$.

For $a = 3$ and $x = 5$ we have $e = -14$, which is divisible by $7$. The next number is $5 \cdot (2 - 15) = -65$, and $1 + 3 \cdot 65 = 196 = 4 \cdot 7^2$. Modulo $49$ it is $33$, and indeed $3 \cdot 33 = 99 = 2 \cdot 49 + 1$. The one after that is $-65 \cdot 197 = -12805$. Modulo $2401$ it is $1601$, and $3 \cdot 1601 = 4803 = 2 \cdot 2401 + 1$.

(Nothing was divided, and nowhere did we use that $ax = xa$. So $1 - ax' = e^2$ holds for square matrices too.)
:::

:::write around short | Round and round
The walk $x' = \tfrac12\left(x - \tfrac1x\right)$ looks for a zero of $x^2 + 1$. Let $x = \frac{\cos t}{\sin t}$. What is $x'$? Find a start from which the walk returns after two steps, and one from which it breaks off after two steps.
+++ hint
$\cos 2t = \cos^2 t - \sin^2 t$ and $\sin 2t = 2\sin t\cos t$.
+++
$x' = \frac{\cos^2 t - \sin^2 t}{2\sin t\cos t} = \frac{\cos 2t}{\sin 2t}$. A step doubles the angle. The quotient does not change if $t$ grows by $180°$.

From $60°$ one comes to $120°$ and then to $240° = 60° + 180°$. So $\tfrac1{\sqrt3}$ goes to $-\tfrac1{\sqrt3}$ and back. From $22.5°$ one comes to $45°$ and then to $90°$, where $x = 0$ and the next step cannot be made. So the walk from $1 + \sqrt2$ goes to $1$, then to $0$, and breaks off.
:::

:::write ends-in-itself proof | Numbers that end in themselves
$5^2$ ends in $5$, $25^2$ ends in $25$, and $625^2$ ends in $625$. Show: if $e^2 - e$ is divisible by $m$, then for $e' = 3e^2 - 2e^3$ the number $e'^2 - e'$ is divisible by $m^2$. Begin with $e = 5$ and $m = 10$, and find a number with eight digits whose square ends in it. What has this to do with Newton's method?
+++ hint
$e' = e^2\,(3 - 2e)$, and $1 - e' = (1 - e)^2\,(1 + 2e)$.
+++
Multiply the two formulas of the hint: $e'(1 - e') = \bigl(e(1 - e)\bigr)^2\,(3 - 2e)(1 + 2e)$. If $m$ divides $e(1 - e)$, then $m^2$ divides $e'(1 - e')$.

From $5$ we get $75 - 250 = -175$, which is $25$ modulo $100$. From $25$ we get $1875 - 31250 = -29375$, which is $625$ modulo $10^4$. From $625$ we get, modulo $10^8$, the number $12890625$, and its square ends in $12890625$.

For $f(e) = e^2 - e$ we have $f'(e) = 2e - 1$ and $(2e - 1)^2 = 1 + 4(e^2 - e)$. So if $m$ divides $e^2 - e$, the slope is its own inverse modulo $m$. Newton's step with $f(e)\,(2e - 1)$ in the place of $\frac{f(e)}{2e - 1}$ is $e - (e^2 - e)(2e - 1) = 3e^2 - 2e^3$. In a ring an element with $e^2 = e$ can [cut the ring into two](/read/dev.ring.splitting.idempotent.one-element).
:::
