---
id: dev.geo.eight.perfect.nothing-lost
title: What must the function do if nothing is to be lost?
status: draft
commission: the reading "what-must-it-do" of the inquiry "nothing-better" in docs/proposals/levels
mathematics: dev.geo.eight.perfect.nothing-lost/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody has left the scene, and one draws a picture from what the witnesses say. In 2003 there was good reason to believe that a certain function exists. It would prove, [by adding it up over all pairs of centres][^bound], that no packing of balls in eight dimensions is denser than the lattice $E_8$. Nobody had this function, and nobody knew a formula for it. But a great deal could be said about it all the same.

[^bound]: If $f(x) \le 0$ for $|x| \ge r$, and $\hat f$ is nowhere negative with $\hat f(0) > 0$, then [no packing is denser](/atom/geo.eight.linear-bound) than $V_n\left(\frac r2\right)^n\frac{f(0)}{\hat f(0)}$. Here $\hat f$ is the Fourier transform and $V_n$ the volume of the unit ball, and $f$ and $\hat f$ decrease at least like $(1 + |x|)^{-n-1}$.

:::write guess line
A lattice reaches a bound exactly. The bound comes from a function $f$ that is nowhere positive beyond the smallest distance. What do you expect of $f$ at the points of the lattice? Guess in one line.
:::

## Two places where something can be lost

Let $\Lambda$ be a lattice whose vectors other than $0$ have at least the length $r$, and let $D$ be its covolume, the volume of one cell. For a single lattice the proof of the bound is one line:

$$f(0)\ \ge\ \sum_{x \in \Lambda} f(x)\ =\ \frac1D \sum_{y \in \Lambda^*} \hat f(y)\ \ge\ \frac{\hat f(0)}D .$$

The equality in the middle is [Poisson’s formula][^poisson]. On its left, the terms with $x \ne 0$ were left out, and they are not positive. On its right the terms with $y \ne 0$ were left out, and they are not negative. So the lattice is at most as dense as the bound allows, and there are exactly two places where something can be lost.

[^poisson]: The dual lattice $\Lambda^*$ consists of all $y$ for which $\langle x, y\rangle$ is a whole number for every $x$ in $\Lambda$. The multiples of $D$ on the line have as their dual the multiples of $\frac1D$.

Let us watch this on the line, with the tent $f(x) = \max(0, 1 - |x|)$ and $r = 1$. [Its transform](/atom/x.geo.eight.line) is $\left(\frac{\sin \pi y}{\pi y}\right)^2$.

::live geo-eight/spacing

With the spacing $1$ both ends of the chain are $1$. The tent is $0$ at every whole number but $0$, and [so is its transform][^hits]. It could not be otherwise. The numbers that were left out on the left are all at most $0$ and add up to $0$, so each of them is $0$, and it is the same on the right.

[^hits]: ![hits]

:::atom geo.eight.equality | When nothing is lost
Let $f$ satisfy the conditions of the bound for $r$, and let $\Lambda$ be a lattice of the covolume $D$ whose vectors other than $0$ have at least the length $r$. If $D = \frac{\hat f(0)}{f(0)}$, then $f(x) = 0$ for all $x \ne 0$ in $\Lambda$, and $\hat f(y) = 0$ for all $y \ne 0$ in $\Lambda^*$.
:::

::drills lost

## The picture of the missing function

The lattice [$E_8$][^e8] has the covolume $1$. Its shortest vectors have the length $\sqrt2$, and it is its own dual. The squares of the lengths of its vectors are the numbers $0, 2, 4, 6, \dots$, and [each of them occurs][^lengths].

[^e8]: It consists of the points of $\mathbb R^8$ whose coordinates are all whole numbers, or all a half more than whole numbers, and have an even sum. For instance $(1, 1, 0, 0, 0, 0, 0, 0)$ and $\left(\frac12, \dots, \frac12\right)$ belong to it.

[^lengths]: ![lengths]
  There are $240\,\sigma_3(m)$ vectors with $|x|^2 = 2m$, where $\sigma_3(m)$ is [the sum of the cubes of the divisors of $m$](/atom/nt.modforms.e8).

Suppose that $f$ is perfect for $E_8$, with $r = \sqrt2$. We may take a function that depends only on the length $|x|$. For if not, we replace its value at $x$ by the mean over [all rotated images of $x$][^mean]. This keeps the signs and the values at $0$ of $f$ and of $\hat f$.

[^mean]: Rotating a function rotates its transform in the same way. So the mean of the rotated functions has the mean of the rotated transforms as its transform.

What do we know now?

- $f(0) = \hat f(0)$, because the covolume is $1$.
- $f$ and $\hat f$ are both $0$ at all the lengths $\sqrt2, 2, \sqrt6, \sqrt8, \dots$

And the signs say still more. Beyond $\sqrt2$ the function $f$ is nowhere positive. So at $2$ it comes up to $0$ from below and [must turn back][^crossing], and the same happens at $\sqrt6$, at $\sqrt8$, and so on. The transform $\hat f$ is nowhere negative at all. It comes down to $0$ and turns back at every one of these lengths, and also at $\sqrt2$. Only $f$ may cross the line at $\sqrt2$, and somewhere up to there it has to come down, as $f(0) > 0$.

[^crossing]: ![crossing]
  If the function has a derivative at such a place, this is $0$. One says that the zero is double.

This is what the witnesses can tell. Here is the function that was found in 2016, together with its transform.

:::figure magic
The horizontal line carries $|x|^2$. All heights are multiplied by $e^{2|x|^2}$, because otherwise one would see nothing beyond the first zero. This changes no sign and no zero.
:::

::drills portrait

## Two functions, and each its own transform

The picture asks for two functions $f$ and $\hat f$ that vanish at almost the same places. It would be easier if there were only one. For functions that depend only on $|x|$ the transform of the transform is the function itself. So put

$$a = \frac{f + \hat f}2, \qquad b = \frac{f - \hat f}2 .$$

Then $\hat a = a$ and $\hat b = -b$, and $f = a + b$, $\hat f = a - b$. [Each of the two is, up to a sign, its own transform][^parts], and one can look for them separately.

[^parts]: ![parts]
  The two parts of the function in the large picture, drawn in the same way.

Is one of them enough? If $\hat f = f$, we would have to look for a single function only.

:::pause no
Can a function with $\hat f = f$ satisfy the conditions for some $r$?
+++
Both conditions would then concern the same function. Beyond $r$ it would be nowhere positive and nowhere negative, and so it would be $0$ there. The next lines say why this cannot be.
:::

Suppose that $f = \hat f$ is $0$ beyond $r$. Go along a line through $0$, in the direction of a vector $e$ of the length $1$. The transform is an integral over a ball only:

$$\hat f(se) = \int_{|x| \le r} f(x)\,e^{-2\pi is\langle x, e\rangle}\,dx .$$

Insert the power series of the exponential function. One gets a power series in $s$ that converges for all $s$. But $\hat f(se) = f(se)$ is $0$ for all $s \ge r$, and [a power series that is $0$ on a whole piece of the line is $0$ everywhere](/atom/ana.complex.identity). So $\hat f(0) = 0$, and that was not allowed.

A function with $\hat f = -f$ is even worse off. For it $\frac{f(0)}{\hat f(0)} = -1$, and the bound would say that every packing has a negative density.

:::atom geo.eight.one-sign | One sign is not enough
For $n \ge 1$ no function on $\mathbb R^n$ with $\hat f = f$, and none with $\hat f = -f$, satisfies the conditions of the bound, whatever $r$ is.
:::

So both are needed, a function $a$ that the transform keeps and a function $b$ whose sign it changes. Both must have double zeros at the lengths $2, \sqrt6, \sqrt8, \dots$, as $f$ and $\hat f$ have. At $\sqrt2$ a simple zero is allowed. And since $f(0) = \hat f(0)$, we have $b(0) = 0$. So there are now two functions to be found, and we know where each of them vanishes.

::drills parts

## Who else reaches the bound?

If the function exists, no packing in eight dimensions is denser than $E_8$. It is tempting to go on: then $E_8$ is the only packing as dense as this.

:::atom geo.eight.false-only | Only the lattice?
Every packing of equal balls in eight dimensions that has the greatest possible density, and one of whose balls has its centre at $0$, is a lattice packing.
:::

[Take one ball away.][^hole] In large regions one ball more or less does not count, and the density is what it was. But a lattice with a hole is no lattice. One may take away infinitely many balls, if they stand ever farther from each other. The density speaks of the packing as a whole and from far away. So the bound says how well space can be filled, and it does not say in how many ways.

[^hole]: ![hole]
  The point on the other side of the centre is still there. In a lattice $-x$ belongs to every $x$.

:::recall guess
This was your guess. How far did you go: that $f$ is $0$ there, that $\hat f$ is $0$ too, that it turns back?
:::

:::write chain proof | The two places, with nothing in front of you
Let $f$ satisfy the conditions of the bound for $r$, and let $\Lambda$ be a lattice whose vectors other than $0$ have at least the length $r$. Suppose that $\Lambda$ reaches the bound, so that its covolume is $\frac{\hat f(0)}{f(0)}$. Prove that $f$ and $\hat f$ vanish at the vectors other than $0$ of $\Lambda$ and of $\Lambda^*$.
+++ hint
Write the sum of $f$ over $\Lambda$ in two ways.
+++
By Poisson’s formula $\sum_{x \in \Lambda} f(x) = \frac1D\sum_{y \in \Lambda^*} \hat f(y)$. The left side is at most $f(0)$, because $f(x) \le 0$ for $x \ne 0$ in $\Lambda$. The right side is at least $\frac{\hat f(0)}D$, because $\hat f$ is nowhere negative. Now $\frac{\hat f(0)}D = f(0)$, so both sides are equal to $f(0)$. Then the terms $f(x) \le 0$ with $x \ne 0$ add up to $0$, and each is $0$. The terms $\hat f(y) \ge 0$ with $y \ne 0$ also add up to $0$, and each is $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When a chain of inequalities ends where it began, each of its steps is an equality. This describes the unknown object before one has it.
- Where a function touches $0$ without changing its sign, look for a double zero.
- A symmetry that gives the identity if applied twice splits everything into a part that it keeps and a part whose sign it changes.
- A function and its Fourier transform cannot both vanish outside of a ball, unless the function is $0$.
- A bound that is reached need not be reached in one way only.
:::

## Problems

:::write slopes proof | Both parts are there, and both cross
Let $f$ be perfect for $E_8$, with $r = \sqrt2$, and let $f$ depend only on $|x|$. Let $a = \frac{f + \hat f}2$ and $b = \frac{f - \hat f}2$. Show that neither $a$ nor $b$ is $0$ everywhere. Suppose also that $f$ and $\hat f$ have derivatives along each ray, and that the derivative of $f$ at the length $\sqrt2$ is $m \ne 0$. Which derivatives do $a$ and $b$ have there?
+++ hint
What would $f$ be if $b$ were $0$ everywhere?
+++ hint
Which signs does $\hat f$ have on both sides of $\sqrt2$?
+++
If $b$ is $0$ everywhere, then $\hat f = f$, and if $a$ is, then $\hat f = -f$. Both are impossible, since one sign is not enough. At $\sqrt2$ the transform is $0$, and on both sides of it nowhere negative. So it has a minimum there, and its derivative is $0$. The derivatives of $a$ and of $b$ are therefore both $\frac m2$. Neither has a double zero at $\sqrt2$, and both cross the line there.
:::
