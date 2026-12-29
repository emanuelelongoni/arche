---
id: dev.ana.pieces.question.too-stiff
title: Why is one number better known than the whole shape?
status: draft
commission: the reading "what-one-question-costs" of the inquiry "finite-pieces" in docs/proposals/levels (issue 1645, lane numerical)
checks: dev.ana.pieces.question.too-stiff/checks/
mathematics: dev.ana.pieces.question.too-stiff/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

A membrane is fixed along the border of a square with the side $1$, and an even load pulls it upwards. We cut the square into $m \times m$ small squares, each of them along the same diagonal into two triangles, and calculate a shape that is flat on every triangle. Then we ask for one number, the volume below the membrane. The true volume is $0.03514$.

| $m$ | error of the slopes | volume | error of the volume |
|---|---|---|---|
| $2$ | $0.1397$ | $0.01563$ | $0.01952$ |
| $4$ | $0.0796$ | $0.02881$ | $0.00634$ |
| $8$ | $0.0415$ | $0.03342$ | $0.00172$ |
| $16$ | $0.0210$ | $0.03470$ | $0.00044$ |

The [error of the slopes][^slopes] is almost halved from line to line, as it should be. The error of the volume falls faster, and in the end it is nearly divided by four. And the volume is too small every time.

[^slopes]: It is the root of $\int|\nabla(u - u_V)|^2$, as in [How does the error fall when the pieces shrink?](/read/dev.ana.pieces.mesh.paper-lantern)

:::write guess line
The volume was calculated from the calculated shape, and from nothing else. How can it be more exact than this shape? A look at the squares of the numbers in the second column may help.
:::

## A finger on a string

Go back to [the string](/read/dev.ana.pieces.best.rope-with-one-corner) between $0$ and $1$, with $-u'' = f$ and $u = 0$ at both ends. It was calculated with straight pieces, and at the corners the heights were exactly right. There is a second reason for this, and it reaches much further than the first one.

We ask for one number, the height $u(y)$ at one place $y$. Can this question be asked in the language of the string itself? We look for a function $z$ with

$$\int_0^1u'z'\,dx = u(y)$$

for all $u$ that are $0$ at both ends. Press a finger against the unloaded string at the place $y$, and look at its shape: two straight pieces with [a corner at $y$][^finger].

[^finger]: ![finger]
  The shape under one push at $y$. Its height at $y$ is $y(1 - y)$.

:::pause
Let $z$ have the slope $1 - y$ to the left of $y$ and the slope $-y$ to the right. Check that $z$ is $0$ at both ends, and that it asks for $u(y)$.
+++
At $y$ the height is $y(1 - y)$ from the left, and from there it falls by $(1 - y) \cdot y$ to $0$. The integral is $(1 - y)\bigl(u(y) - u(0)\bigr) - y\bigl(u(1) - u(y)\bigr) = (1 - y)u(y) + y\,u(y) = u(y)$.
:::

Let $V$ be the space of the polygons with our corners, and $u_V$ the calculated one. Ask $z$ about the error:

$$u(y) - u_V(y) = \int_0^1(u - u_V)'z'\,dx .$$

But we know something about the error. [No function in $V$ sees it][^unseen]: the integral of $(u - u_V)'w'$ is $0$ for every $w \in V$. If $y$ is one of the corners, then $z$ itself is a polygon with a corner at the right place. It lies in $V$. So the error at $y$ is $0$.

[^unseen]: Both $u$ and $u_V$ give the right answers to all questions from $V$. Subtract.

And if $y$ is not a corner? Then we may still subtract from $z$ any $w \in V$, for free:

$$u(y) - u_V(y) = \int_0^1(u - u_V)'(z - w)'\,dx .$$

On the right there are now two small things. One is the error of the solution. The other one is the error with which $V$ can imitate the *question*.

::drills push

Move your finger along the string.

::live ana-pieces/own-question

## Every question has its shape

Nothing in this was special to strings. Let $H$ be a Hilbert space and $a$ a form with $|a(v, w)| \le C\|v\|\|w\|$ and $a(v, v) \ge c\|v\|^2$, where $0 < c \le C$. A question is a continuous linear map $\ell : H \to \mathbb R$: a volume, the mean height over a part of the region, the mean slope there in one direction. For every such question there is [exactly one $z$][^exists] with $a(v, z) = \ell(v)$ for all $v$.

[^exists]: This is the [lemma of Lax and Milgram](/atom/ana.hilbert.lax-milgram), for the form with its two places exchanged. In the plane "the height at one point" is not such a question. It is not continuous in the norm of the slopes: a membrane does not resist a needle.

:::atom ana.pieces.question | What one question costs
Let $u$ be the true solution and $u_V$ the calculated one in the subspace $V$. For every question $\ell$ with its function $z$, and for every $w \in V$,

$$\ell(u) - \ell(u_V) = a(u - u_V,\ z - w) .$$

So $|\ell(u) - \ell(u_V)| \le C\,\|u - u_V\|\,\|z - w\|$. If $z \in V$, the answer is exact.
:::

:::pause
Suppose that $V$ can imitate both $u$ and $z$ up to a constant times $h$. How good is the answer to the question?
+++
The first factor is at most a constant times $h$ by Céa's lemma, and for the best $w$ so is the second one. The product is at most a constant times $h^2$.
:::

That is why the volume is so much better than the slopes. The shape has an error of the size $h$, but the question does not feel this error in full. Most of it is made of [small ripples to both sides][^ripples], and a smooth question averages them out.

[^ripples]: ![ripples]
  The error of the slope of a string with even load. On each piece it has the mean $0$.

## The load asks about itself

For the volume we can say more. With an even load $f = 1$ the volume is $\int u = f(u)$. So the question is the load itself, $\ell = f$. Which $z$ belongs to it? The one with $a(v, z) = f(v)$ for all $v$. If $a$ is symmetric, this is the solution $u$!

Then we may take $w = u_V$, and both factors are the same:

$$f(u) - f(u_V) = a(u - u_V,\ u - u_V) .$$

The error of the volume is not only about the square of the error of the slopes. It *is* the square. Look at the table again: $0.1397^2 \approx 0.0195$. And a square is never negative. So the calculated volume is never too large.

:::pause
Is there a reason that one can feel, why the calculated membrane gives way too little?
+++
We have forbidden it all shapes that are not flat on the triangles. A thing with fewer ways to give way is stiffer. Under the same load it moves less.
:::

Engineers know this. A bridge that is calculated in this way appears a little [stiffer than the real one][^work], and the calculation errs in a known direction. If one can also bound the volume from above, one has it between two numbers, without knowing the shape. The problem at the end does this with one tent and one guess.

[^work]: More exactly: the work $f(u)$ of the load is too small. A single point may also move too much.

::drills load

## All heights at once

One more question, and it is a strange one. How large is the error of the *heights* as a whole, $\|u - u_V\|_{L^2}$? This is not a linear question, since the unknown error occurs in it twice. But let $e = u - u_V$ and ask

$$\ell(v) = \int e\,v .$$

For the error itself the answer is $\ell(e) = \int e^2$, the number that we want. We do not know the question that we are asking. That does not matter. Its function $z$ is the shape of the membrane [under the load $e$][^nitsche].

[^nitsche]: The trick is due to J.-P. Aubin and J. Nitsche, in the years 1967 and 1968.

What do we know about $z$? Suppose that every load $g$ gives a shape whose second derivatives are at most a constant times the load, in the mean of squares. Then $V$ imitates $z$ up to a constant times $h\|e\|$, and

$$\|e\|^2 \le \text{const} \cdot h\,\|f\| \cdot h\,\|e\| .$$

Divide by $\|e\|$.

:::atom ana.pieces.heights | Heights are better known than slopes
Let a region in the plane with straight sides be cut into triangles that meet only in whole sides or in corners. Let $h$ be the longest side of all, and let each triangle have an angle whose sine is at least $\sigma > 0$. Suppose that for each $g$ in $L^2$ the solution $z$ of $-\Delta z = g$ with the value $0$ on the border is continuous up to the border and satisfies $\|D^2z\| \le B\,\|g\|$. Then

$$\|u - u_V\| \le \Bigl(13\,B\,\frac h\sigma\Bigr)^2\|f\| .$$

All norms are those of $L^2$.
:::

For polygons without a corner that points inwards the assumption holds. This is again [the theorem that we quoted](/read/dev.ana.pieces.mesh.paper-lantern) from the literature.

:::recall guess
What had you made of the squares?
:::

:::write whole-proof proof | The volume is too small
Let $a$ be a symmetric bilinear form on a real vector space $H$ with $a(v, v) > 0$ for $v \ne 0$. Let $f$ be linear, $u \in H$ with $a(u, v) = f(v)$ for all $v \in H$, and let $u_V$ in a subspace $V$ satisfy $a(u_V, v) = f(v)$ for all $v \in V$. Prove that $f(u) - f(u_V) = a(u - u_V, u - u_V)$. Conclude that $f(u_V) \le f(u)$. When does equality hold?
+++ hint
Write $f(u) - f(u_V)$ as $a(u, u - u_V)$. What may you subtract from the first place?
+++
Let $e = u - u_V$. We have $f(e) = a(u, e)$, so $f(u) - f(u_V) = a(u, e)$.

For $v \in V$ we have $a(e, v) = a(u, v) - a(u_V, v) = f(v) - f(v) = 0$. As $u_V \in V$ and $a$ is symmetric, $a(u_V, e) = a(e, u_V) = 0$. Subtract this: $f(u) - f(u_V) = a(u, e) - a(u_V, e) = a(e, e)$.

This is at least $0$, and it is $0$ only for $e = 0$. So $f(u_V) \le f(u)$, with equality exactly for $u_V = u$, that is, if $u$ lies in $V$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear question about the solution can be asked by a function $z$. The error of the answer is a product: the error of the solution and the error with which the space imitates $z$.
- If $z$ itself lies in the space, the answer is exact. For a string and the height at a corner, $z$ is the shape under one finger.
- If the form is symmetric and the load asks about itself, the error is a square. So the calculated membrane never gives way too much.
- One can ask a question without knowing it. The error may ask about itself.
:::

## Problems

::problem x.ana.pieces.one-tent

:::write two-fingers proof | Two fingers
Let $z_x$ be the shape of the unloaded string under one push at the place $x$, so that $\int v'z_x' = v(x)$ for all $v$. Prove that $z_x(y) = z_y(x)$: a push at $x$ lifts the place $y$ as much as a push at $y$ lifts the place $x$. Does the same hold for the calculated shapes, if the push at $x$ and the push at $y$ are both calculated in the same space $V$?
+++ hint
Which number is $\int z_x'z_y'$?
+++
Put $v = z_x$ into the equation for $y$: $\int z_x'z_y' = z_x(y)$. Put $v = z_y$ into the equation for $x$: $\int z_y'z_x' = z_y(x)$. The two integrals are the same.

Let $Z_x$ and $Z_y$ in $V$ be the calculated shapes. They satisfy $\int v'Z_x' = v(x)$ and $\int v'Z_y' = v(y)$ for all $v \in V$. Both are elements of $V$, so one may put $v = Z_x$ into the second equation and $v = Z_y$ into the first one. Again $Z_x(y) = \int Z_x'Z_y' = Z_y(x)$. The calculation keeps this law exactly, although the shapes themselves may be wrong.
:::
