---
id: dev.ana.linearise.derivative.step-that-vanished
title: What takes the place of the slope?
status: draft
commission: the reading "slope-becomes-map" of the inquiry "best-linear" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.linearise.derivative.step-that-vanished/checks/
mathematics: dev.ana.linearise.derivative.step-that-vanished/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Square $1.01$ on a calculator. You get $1.0201$, nearly $1.02$. Square $1.001$: nearly $1.002$. Near $1$ squaring nearly doubles every small step. That is what we mean by saying that the slope of $x^2$ at $1$ is $2$.

Now square a table of numbers. Take the matrix $S = \begin{pmatrix}1 & 0\\0 & -1\end{pmatrix}$. It is a mirror, and its square is $1$, the matrix that does nothing. Make a small step away from it:

$$\begin{pmatrix}1 & 0.01\\0.01 & -1\end{pmatrix}^2 = \begin{pmatrix}1.0001 & 0\\0 & 1.0001\end{pmatrix} .$$

Where is the step? For numbers $0.01$ became about $0.02$. Here it has nearly vanished. Another step, with $0.01$ in the first entry of the first row and $0$ elsewhere, comes out nearly doubled again.

:::write guess line
What is the slope of "squaring" at the place $S$? Is it a number? Is it a matrix? What should it tell us about every small step?
:::

## Sort by size

Let $A$ be a square matrix and $H$ a small one of the same size. Multiply out, and [be careful with the order][^order]:

$$(A + H)^2 = A^2 + AH + HA + H^2 .$$

[^order]: $AH$ and $HA$ are different in general. For numbers they are equal, and $AH + HA$ becomes the familiar $2AH$.

The first term is the old value. The last one is tiny: if one divides $H$ by a hundred, $H^2$ is divided by ten thousand. What remains is $AH + HA$. This is what happens to the step $H$.

:::pause
Calculate $SH + HS$ for the mirror $S$ and $H = \begin{pmatrix}p & q\\r & s\end{pmatrix}$. Which steps vanish?
+++
$SH = \begin{pmatrix}p & q\\-r & -s\end{pmatrix}$ and $HS = \begin{pmatrix}p & -q\\r & -s\end{pmatrix}$, so $SH + HS = \begin{pmatrix}2p & 0\\0 & -2s\end{pmatrix}$. The steps with $p = s = 0$ vanish, up to the tiny term. Our first step was one of them.
:::

So no single number tells us what happens at $S$, and [no single matrix][^left] by which one could multiply $H$ on the left. The answer is a *rule* that takes each step to a step: $H \mapsto AH + HA$. This rule is linear in $H$. That is what takes the place of the slope.

::live ana-linearise/own-step

[^left]: Suppose that $MH = SH + HS$ for all $H$. For $H = 1$ this gives $M = 2S$. But then no step except $0$ would vanish, for $2S$ is invertible.

:::atom ana.linearise.derivative | The derivative is a linear map
Let $V$ and $W$ be normed spaces, both real or both complex. Let $f$ be a map to $W$ from [an open part][^open] $U$ of $V$, and let $a$ be a point of $U$. Then $f$ is *differentiable* at $a$ if there is a [bounded][^bounded] linear map $A : V \to W$ with

$$f(a + h) = f(a) + Ah + r(h) ,$$

where the error $r(h)$ is small even in comparison with the step: $\frac{\|r(h)\|}{\|h\|} \to 0$ as $h \to 0$. The map $A$ is called the *derivative* of $f$ at $a$, and one writes $Df(a)$ for it.
:::

For the square of a matrix [this is satisfied][^matrixnorm]: $H \mapsto AH + HA$ is linear, and the error $H^2$ has at most the length $\|H\|^2$.

[^matrixnorm]: Take the norm of $A$ as a map, so that $\|AB\| \le \|A\|\,\|B\|$. Then $\|AH + HA\| \le 2\,\|A\|\,\|H\|$. Every other norm on the matrices gives the same derivatives, because the dimension is finite.

[^bounded]: There is a number $C \ge 0$ with $\|Ah\| \le C\,\|h\|$ for all $h$. The smallest such $C$ is the norm $\|A\|$. From a space of finite dimension every linear map is bounded.

[^open]: A part $U$ of $V$ is *open* if around each of its points a whole ball belongs to $U$. So one may step from $a$ in all directions.

[The function acts on points, the derivative on steps.][^steps] For a number $a$ and $f(x) = x^2$ the derivative at $a$ is the map $h \mapsto 2ah$. The old slope $f'(a)$ is the number by which this map multiplies.

[^steps]: ![grid]
  In [the language of points and shifts](/read/dev.grp.actions.torsor.points-without-origin) $f$ takes points to points, and $Df(a)$ takes shifts to shifts. The picture shows a net of small squares near $a$. Bent, in green: its image under $f$. Straight, in red: what one gets if each point $a + h$ goes to $f(a) + Df(a)h$.

:::note
*Where you have used this.* The earth is round, and the map of your city is flat. Near a chosen point of the city, small steps on the earth become steps on the paper by a rule that is almost linear. If the map is smooth, the error divided by the length of the step tends to $0$ as the step shrinks.
:::

::drills steps

## Is it enough to look along lines?

A linear map is known if one knows what it does to each direction. So take a direction $v$ and go from $a$ to $a + tv$ with a small number $t$. Then $f(a + tv) - f(a) = t\,Df(a)v + r(tv)$. Divide by $t$, and let $t$ go to $0$:

$$Df(a)v = \lim_{t \to 0}\frac{f(a + tv) - f(a)}t .$$

[^error]: For $v \ne 0$ the length of $\frac{r(tv)}t$ is $\|v\| \cdot \frac{\|r(tv)\|}{\|tv\|}$, and this goes to $0$. For $v = 0$ both sides are $0$.

[The error has disappeared][^error]. The formula says two things. First, there is only one derivative, for the right side does not mention it. Second, one can find it with slopes of the old kind, along lines.

:::atom ana.linearise.false-directions | Do the lines decide?
Let $f$ be a function on the plane with numbers as values, and let $A$ be a linear map from the plane to the numbers. Suppose that along every line through $0$ the slope is the right one: $\frac{f(tv) - f(0)}t \to Av$ as $t \to 0$, for every $v$. Then $f$ is differentiable at $0$, and $Df(0) = A$.
:::

:::pause
Build a wall of height $1$ over the [parabola][^ridge] $y = x^2$, but leave out the point $0$. At all other points of the plane, also at $0$, the height is $0$. What does somebody see who walks through $0$ along a straight line? Is this function differentiable at $0$?
+++
A straight line through $0$ meets the parabola in at most one other point. Before that the ground is flat. So every walker sees the slope $0$, and $A = 0$ fits.

But the points of the wall come as close to $0$ as one likes, and there the height is $1$. The function is not even continuous at $0$. The claim is false.
:::

[^ridge]: ![ridge]
  Seen from above: in red the foot of the wall, with a gap at $0$, and some lines through $0$. The flatter the line, the sooner it meets the wall. The two axes never do.

For each direction there is a safe distance. But it becomes smaller and smaller as the line turns towards the horizontal axis. The definition of the derivative asks, for each bound on the error, for *one* safe distance that serves all directions of length $1$. It is [the promise that we know][^pace], again.

::live ana-linearise/wall

[^pace]: The quotients must settle at one pace for all directions of length $1$. [May one differentiate a limit?](/read/dev.ana.exchange.derivative.stairs-and-diagonal)

::drills lines

## Steps through two machines

Now the rules. In one variable the chain rule multiplies two slopes. What does it do here?

Let $f$ take $V$ to $W$, and let $g$ take $W$ to $Z$. (It is enough that $f$ is defined on an open part around $a$, and $g$ on one around $f(a)$.) A small step $h$ goes into $f$, and a step of nearly $Df(a)h$ comes out. This goes into $g$, and so on. Do the errors stay small?

:::write chain proof | The rule in one line, and its reason
Let $f$ be differentiable at $a$, and $g$ at $b = f(a)$. Write $A = Df(a)$ and $B = Dg(b)$, with

$$f(a + h) = b + Ah + r(h), \qquad g(b + k) = g(b) + Bk + s(k) .$$

1. Put the one into the other. What is $k$? Which two errors do you get?
2. Show that each of them is small in comparison with $\|h\|$.
3. Which rule comes out? What happened to the product of the slopes?
+++ hint
Show first that $\|k\| \le (\|A\| + 1)\,\|h\|$ for all small $h$.
+++
1. $k = Ah + r(h)$, and $g(f(a + h)) = g(b) + BAh + Br(h) + s(k)$. The errors are $Br(h)$ and $s(k)$.
2. $\|Br(h)\| \le \|B\|\,\|r(h)\|$, and $\|r(h)\|$ is small in comparison with $\|h\|$. For small $h$ we have $\|r(h)\| \le \|h\|$, so $\|k\| \le (\|A\| + 1)\,\|h\|$. Let $\varepsilon > 0$. For small $k$, and so for small $h$, $\|s(k)\| \le \varepsilon\,\|k\| \le \varepsilon\,(\|A\| + 1)\,\|h\|$. As $\varepsilon$ may be as small as we like, this error is small in comparison, too.
3. The derivative of $g \circ f$ at $a$ is $BA$: first $A$, then $B$. It is bounded, for $\|BAh\| \le \|B\|\,\|A\|\,\|h\|$. In one variable the two maps multiply by numbers, and doing one after the other multiplies the numbers.
:::

:::atom ana.linearise.chain | The chain rule
Let $f$ be differentiable at $a$, and let $g$ be differentiable at $f(a)$. Then $g \circ f$ is differentiable at $a$, and

$$D(g \circ f)(a) = Dg(f(a)) \circ Df(a) .$$
:::

[The derivative of a chain is the chain of the derivatives][^elsewhere], each taken at the point that one has reached. It could not be simpler.

[^elsewhere]: Mark the point $a$ in the source and $f(a)$ in the target. Then differentiating respects chains, and the map that changes nothing has as its derivative the map that changes no step. These are the two rules for a *functor*. So if $f$ and $g$ undo each other, in both orders, and both are differentiable, then $Df(a)$ and $Dg(f(a))$ undo each other too, with nothing to calculate. [What must a construction do to maps?](/read/dev.cat.natural.preserves.through-and-back)

## Products keep their order

There are many products: of numbers, of matrices, the inner product of two real vectors, a matrix times a vector. What they share is that they are linear in each factor, and that [the product of small things is small][^bilinear].

[^bilinear]: Exactly: there is a number $C \ge 0$ with $\|\beta(x, y)\| \le C\,\|x\|\,\|y\|$ for all $x$ and $y$. Then $\beta$ is a *bounded bilinear map*.

:::atom ana.linearise.product | One product rule for all products
Let $\beta(x, y)$ be linear in $x$ and in $y$, with $\|\beta(x, y)\| \le C\,\|x\|\,\|y\|$ for a number $C \ge 0$. If $f$ and $g$ are differentiable at $a$, so is $p(x) = \beta(f(x), g(x))$, and

$$Dp(a)h = \beta(Df(a)h,\ g(a)) + \beta(f(a),\ Dg(a)h) .$$
:::

:::pause
Why? Expand $\beta(x + h, y + k)$, and use the chain rule.
+++
$\beta(x + h, y + k) = \beta(x, y) + \beta(h, y) + \beta(x, k) + \beta(h, k)$. Let $\|h\| + \|k\|$ be the length of the step $(h, k)$. The two middle terms are linear in it, and together at most $C\,(\|x\| + \|y\|)$ times as long. The last term has at most the length $C\,\|h\|\,\|k\| \le C\,(\|h\| + \|k\|)^2$, so it is small in comparison. So $\beta$ is differentiable.

Now use the chain rule for "first the pair $(f, g)$, then $\beta$". The pair has the derivative $h' \mapsto (Df(a)h', Dg(a)h')$, because the errors of $f$ and $g$ are both small in comparison with $h'$. So put in $x = f(a)$, $y = g(a)$, $h = Df(a)h'$ and $k = Dg(a)h'$.
:::

From this the derivative of $A^3 = A \cdot A \cdot A$ can be read off: each factor has its turn, and the others stay where they are,

$$H \mapsto HAA + AHA + AAH .$$

And $\frac1x$, with its slope $-\frac1{x^2}$? For matrices it becomes $A^{-1}$.

:::pause
Suppose that $f(A) = A^{-1}$ is differentiable at the invertible matrix $A$. Differentiate both sides of $A \cdot f(A) = 1$, and find $Df(A)H$.
+++
$H\,A^{-1} + A \cdot Df(A)H = 0$, so $Df(A)H = -A^{-1}HA^{-1}$. For numbers this is $-\frac h{a^2}$. The two factors $\frac1a$ have gone to the two sides of $h$.
:::

That it *is* differentiable [must be checked][^inverse], for we have only calculated what the derivative would have to be.

[^inverse]: For small $H$ the matrix $A + H$ is invertible, too, and [the inverse is continuous](/atom/ana.contract.perturbation). Moreover $(A + H)^{-1} - A^{-1} + A^{-1}HA^{-1} = \bigl(A^{-1} - (A + H)^{-1}\bigr)HA^{-1}$, as one sees by multiplying with $A + H$ on the left. The bracket goes to $0$ with $H$. So the error is small in comparison with $\|H\|$. The same holds for [bounded linear maps](/atom/ana.linearise.eg-inverse) of a complete normed space to itself that have a bounded inverse.

::drills rules

::live ana-linearise/own-step show=inverse

:::recall guess
The slope of squaring at $S$ is the linear map $H \mapsto SH + HS$. It takes some steps to $0$ and doubles the size of others.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The derivative of $f$ at $a$ is the bounded linear map that takes small steps from $a$ to steps from $f(a)$, up to an error that is small in comparison with the step.
- One finds it by expanding $f(a + h)$ and sorting by size, or by going along lines. That all lines agree with one linear map does not prove that there is a derivative.
- The derivative of "first $f$, then $g$" at $a$ is "first $Df(a)$, then $Dg(f(a))$".
- In a product each factor has its turn, and the order stays. So the derivative of $A^2$ is $H \mapsto AH + HA$.
- For a function of one number with numbers as values, the linear map multiplies by a number, and this number is the slope.
:::

## Problems

:::write lengths proof | The slope of a length
1. Let $V \ne \{0\}$ be a real normed space. Show that $x \mapsto \|x\|$ is not differentiable at $0$.
2. Let $V$ be the plane or the space with the usual length $|x| = \sqrt{\langle x, x\rangle}$. Find the derivative of $|x|$ at $a \ne 0$. Which steps does it take to $0$?
3. Now measure the length of the point $(x, y)$ of the plane by $\max(|x|, |y|)$, the larger of the sizes of its two coordinates. At which points is this differentiable?
4. Compare the third part with a picture of all points of length $1$.
+++ hint
For the second part begin with $\langle x, x\rangle$ and the product rule. For the third part look at small steps from a point with $|x| = |y|$.
+++
1. Take $v \ne 0$. The quotient $\frac{\|tv\|}t$ is $\|v\|$ for $t > 0$ and $-\|v\|$ for $t < 0$. So it has no limit.
2. The derivative of $\langle x, x\rangle$ at $a$ is $h \mapsto \langle h, a\rangle + \langle a, h\rangle = 2\langle a, h\rangle$. The square root has at $s > 0$ the slope $\frac1{2\sqrt s}$. By the chain rule the derivative of $|x|$ is $h \mapsto \frac{\langle a, h\rangle}{|a|}$. It takes to $0$ the steps at right angles to $a$. So for small steps to the side the length hardly changes.
3. Where $|x| > |y|$, the length is $|x|$ near the point, and this is differentiable for $x \ne 0$. In the same way for $|x| < |y|$. If $|x| = |y| \ne 0$, replace $x$ by $x + t\,\frac{x}{|x|}$, so that its size becomes $|x| + t$. For small $t > 0$ the length grows by $t$. For small $t < 0$ it stays, because $|y|$ holds it. So the slopes in $t$ from the two sides are $1$ and $0$, and there is no derivative. For the point $0$ use part 1. So it is differentiable exactly at the points with $|x| \ne |y|$.
4. The points of length $1$ form a square. The points without a derivative are exactly the points of its two diagonals, prolonged without end. On the square itself these are the four corners.
:::

:::write chords proof | Chords in a table
Let $f(X) = X^m$ for square matrices with $n$ rows, with a whole number $m \ge 1$. The power with the exponent $0$ is $1$, also for the matrix $0$ and the number $0$.

1. Show for every square matrix $A$ that $Df(A)H = \sum_{j = 0}^{m - 1}A^jHA^{m - 1 - j}$.
2. Now let $A$ be diagonal, with the real entries $a_1, \dots, a_n$ on the diagonal, and let $h_{ik}$ be the entries of $H$. Show that the entry of $Df(A)H$ in row $i$ and column $k$ is $h_{ik}$ times a number that depends only on $a_i$ and $a_k$. Find this number for $a_i = a_k$ and for $a_i \ne a_k$.
3. You know this number. What is it on the graph of $x^m$?
4. For which diagonal matrices $A$ does the derivative of squaring at $A$ take some step $H \ne 0$ to $0$? Compare with the mirror $S$.
+++ hint
$(a - b)(a^{m - 1} + a^{m - 2}b + \dots + b^{m - 1}) = a^m - b^m$.
+++
1. Each of the $m$ factors has its turn. Formally: for $m = 1$ it is clear, and by the product rule for $X^m \cdot X$ the derivative of $X^{m + 1}$ is $\bigl(\sum_jA^jHA^{m - 1 - j}\bigr)A + A^mH$, which is the sum for $m + 1$.
2. Multiplying by $A^j$ on the left multiplies row $i$ by $a_i^j$, and by $A^{m - 1 - j}$ on the right column $k$ by $a_k^{m - 1 - j}$. So the number is $\sum_ja_i^ja_k^{m - 1 - j}$. For $a_i = a_k$ it is $m\,a_i^{m - 1}$. For $a_i \ne a_k$ it is $\frac{a_i^m - a_k^m}{a_i - a_k}$.
3. It is the slope of the chord between the points over $a_i$ and $a_k$, and for $a_i = a_k$ the slope at this point. So at a diagonal matrix the derivative multiplies each entry of $H$ by a number from a table. In row $i$ and column $k$ stands the slope of the chord between the points over $a_i$ and $a_k$, or, where $a_i = a_k$, the slope of the tangent there.
4. For $m = 2$ the number is $a_i + a_k$. So some step vanishes exactly if $a_i + a_k = 0$ for some $i$ and $k$, where $i = k$ is allowed. For $S$ it is $1 + (-1) = 0$: the chord of the parabola between $1$ and $-1$ is level.
:::
