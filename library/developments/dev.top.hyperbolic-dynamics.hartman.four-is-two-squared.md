---
id: dev.top.hyperbolic-dynamics.hartman.four-is-two-squared
title: When is a map, up to new names for the points, the same as its linear part?
status: draft
commission: the reading "when-map-same-as-linear" of the inquiry "fixed" in docs/proposals/levels
checks: dev.top.hyperbolic-dynamics.hartman.four-is-two-squared/checks/
mathematics: dev.top.hyperbolic-dynamics.hartman.four-is-two-squared/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Take the step $F(x, y) = (2x,\ 5y + x^2)$. Near $(0, 0)$ the term $x^2$ is small, and without it the step would be linear: $(2x, 5y)$. Can one get rid of the term by choosing better coordinates?

Try $v = y + c\,x^2$ in place of $y$, with some number $c$. One step makes of $v$
$$5y + x^2 + c\,(2x)^2 = 5y + (1 + 4c)\,x^2 .$$
This should be $5v = 5y + 5c\,x^2$. So we need $1 + 4c = 5c$, and $c = 1$ does it. In the coordinates $x$ and $v = y + x^2$ the step *is* linear. The term was only a badly chosen ruler.

Now do the same with $F(x, y) = (2x,\ 4y + x^2)$.

:::write guess line
Which $c$ do you find? And what does this mean: is this step still the same as its linear part $(2x, 4y)$, if one may give new names to the points?
:::

## A term that keeps step

With $4y$ the condition is $1 + 4c = 4c$. There is no such $c$. Whatever multiple of $x^2$ one adds, the term $x^2$ stays.

:::pause why-four
What is special about the number $4$ here? For which numbers $m$ in $(2x,\ my + x^2)$ does the trick work, and with which $c$?
+++
The condition is $1 + 4c = mc$, so $c = \frac1{m - 4}$ for $m \ne 4$. In each step $x$ is doubled, so $x^2$ is multiplied by $4$. If $y$ is multiplied by $4$ too, *the term $x^2$ keeps step with $y$*. No multiple of it can be told apart from $y$ by looking at the factor.
:::

::live top-fixed/absorb

One says that there is a *resonance*: $4 = 2^2$, an eigenvalue is a product of at least two eigenvalues. A factor may be repeated, and the eigenvalue itself may be among the factors, as in $2 = 2^2 \cdot \frac12$. Would another formula help, a cube or a sine? The closing problem shows that no change of coordinates can do it that has two continuous derivatives and an invertible derivative at $0$. So it seems that this map is really different from its linear part.

But we have learned that [a continuous change of names sees much less](/read/dev.top.fixed.one-step-decides.half-and-sine) than a smooth one. It does not even see the speed. Does it see this term?

## What a continuous eye can see

It cannot see it. This is a theorem, and it is much more general. Before we state it, look for its limits.

:::pause limits
When is a map *not* the same as its linear part near a fixed point, even under continuous names? Compare $x - x^3$ and $x^2$ with their linear parts at $0$.
+++
The linear part of $x - x^3$ is $x \mapsto x$, which moves nothing. But $x - x^3$ moves every near point except $0$. The linear part of $x^2$ is the step that sends everything to $0$ at once. But $x^2$ sends only $0$ to $0$. In both cases no change of names can help.
:::

In the first example the eigenvalue is $1$. If the linear part does nothing, the small rest is all there is. In the second the derivative is $0$ and forgets everything. So we ask for two things: the matrix is invertible, and no eigenvalue has the absolute value $1$. Such a matrix is called *hyperbolic*.

A hyperbolic matrix has [two spaces][^split]: the vectors that are carried to $0$ by repeating $A$, and those that are carried to $0$ by repeating $A^{-1}$.

[^split]: Split the space by the eigenvalues inside and outside the unit circle, as [for the stability of a fixed point](/read/dev.top.fixed.eigenvalues.beyond-a-million). Nothing is left on the circle. On each part one takes a norm that fits.

:::atom top.hyperbolic-dynamics.splitting | What comes in and what goes out
Let $A$ be a hyperbolic real $n \times n$ matrix, and let $E^s$ be the set of all $x$ with $A^kx \to 0$, and $E^u$ the set of all $x$ with $A^{-k}x \to 0$ for $k \to \infty$. These are subspaces, $\mathbb R^n = E^s \oplus E^u$, and $A$ maps each of them onto itself. There are a norm and a number $\lambda < 1$ with
$$|x| = \max(|x^s|, |x^u|) , \quad |Ax^s| \le \lambda\,|x^s| , \quad |A^{-1}x^u| \le \lambda\,|x^u| .$$
Here $x^s$ and $x^u$ are the parts of $x$ in the two spaces.
:::

The letters stand for *stable* and *unstable*. One of the two spaces can be $\{0\}$, as in our example, where everything goes out.

:::atom top.hyperbolic-dynamics.hartman | Hartman and Grobman
Let $F$ be continuously differentiable near $0 \in \mathbb R^n$ with $F(0) = 0$, and let $A = DF(0)$ be hyperbolic. There are an open set $V$ with $0 \in V$ and a homeomorphism $h$ from $V$ to an open set, with $h(0) = 0$ and
$$h(F(x)) = A\,h(x) \qquad\text{for all } x \in V \text{ with } F(x) \in V .$$
:::

:::recall guess
This was your guess about the step with $4y$. Compare:
:::

There is no $c$. But there is a change of names that is continuous in both directions and turns the step into $(2x, 4y)$. For this step one can even write it down, with a logarithm in place of the number $c$. You will meet it in the closing problem.

::drills hyperbolic

## Why it is true

How does one find a dictionary $h$ for a map of which one knows only that it is nearly linear? Let us first change the question. Only a small ball around $0$ matters. There the rest $F - A$ is small and changes slowly. Outside the ball we may replace it by something harmless, so that we get a map of the whole space,
$$f = A + \varphi ,$$
where $\varphi$ is bounded and satisfies $|\varphi(x) - \varphi(y)| \le \varepsilon\,|x - y|$ with an $\varepsilon$ as small as we like.

On the line one can see how. Let the rest $R = F - A$ have a derivative of size at most $\varepsilon$ on $[-r, r]$. Put $\varphi = R$ there, and let $\varphi$ keep the value $R(r)$ on the right of $r$ and $R(-r)$ on the left of $-r$. Now it is bounded and still changes slowly, and in $[-r, r]$ the map is the old one. In more dimensions one does the same along each ray from $0$, and the factor is at most doubled.

Now look for the dictionary in the form $h(x) = x + u(x)$ with a bounded $u$. Nobody is given a name far from his place. The condition $h(f(x)) = A\,h(x)$ becomes
$$u(f(x)) = A\,u(x) - \varphi(x) .$$

This is an equation for the unknown function $u$. It connects the values at $x$ and at $f(x)$, one step later. Split it into its two parts.

:::write directions proof | Forwards and backwards
Suppose first that $A$ only shrinks, $|Av| \le \lambda|v|$ with $\lambda < 1$, and that $f$ is a homeomorphism. Show that there is exactly one bounded $u$. Then suppose that $A$ only enlarges, $|A^{-1}v| \le \lambda|v|$, and do the same.
+++ hint
Solve the equation for one of the two values of $u$, in such a way that $u$ is a fixed point of a contraction. Take $\sup_x|u(x) - w(x)|$ as the distance of two bounded functions.
+++
If $A$ shrinks, compute $u$ at $f(x)$ from $u$ at $x$. With $y = f(x)$,
$$u(y) = A\,u(f^{-1}(y)) - \varphi(f^{-1}(y)) .$$
The right side is a map $u \mapsto Tu$ of bounded functions. For two functions $u$ and $w$ the values of $Tu$ and $Tw$ differ by at most $\lambda\,\sup|u - w|$. The space of bounded functions is [complete][^complete]. So [there is exactly one fixed point](/read/dev.ana.contract.banach.repeating-a-step).

If $A$ enlarges, go the other way and compute $u$ at $x$ from $u$ at $f(x)$:
$$u(x) = A^{-1}\bigl(u(f(x)) + \varphi(x)\bigr) .$$
Again two functions come closer by the factor $\lambda$.
:::

[^complete]: Let $u_1, u_2, \dots$ be a Cauchy sequence for this distance. At each $x$ the values $u_j(x)$ form a Cauchy sequence in $\mathbb R^n$, so they have a limit $u(x)$. If $|u_i(x) - u_j(x)| \le \delta$ for all $x$ and all large $i$ and $j$, let $i$ grow: then $|u(x) - u_j(x)| \le \delta$ for all $x$. So $u$ is bounded, and the $u_j$ tend to $u$ uniformly. If all $u_j$ are continuous, $u$ is continuous too.

*What shrinks is computed forwards, what grows is computed backwards.* For a hyperbolic matrix one does the first with the part of $u$ in $E^s$ and the second with the part in $E^u$, both at the same time. This is why no eigenvalue may lie on the unit circle: there neither direction is a contraction.

So there is exactly one bounded $u$. It is even continuous, because the same map $T$ is a contraction on the continuous bounded functions, and they are complete too. What is missing is that $h$ has an inverse.

:::pause inverse
Exchange $f$ and $A$: in the same way there is a unique $k = \mathrm{id} + w$ with a bounded $w$ and $k(A(x)) = f(k(x))$. What is $k(h(x))$?
+++
We have $k(h(f(x))) = k(A\,h(x)) = f(k(h(x)))$. So $k \circ h$ translates $f$ into itself, and it differs from the identity by a bounded function. The identity does so as well. Since there is only one such map, $k \circ h = \mathrm{id}$. In the same way $h \circ k = \mathrm{id}$.
:::

*Uniqueness has done the work.* We never had to look at $h$ itself. (For the exchange one needs the equation with $f$ on the right side, where $\varphi$ is taken at $k(x)$. The contraction then has the factor $\lambda + \varepsilon$ in place of $\lambda$, and this is why $\varepsilon$ must be small.)

:::atom top.hyperbolic-dynamics.global | A small change changes only the names
Let $A$ be hyperbolic, with a fitting norm and the factor $\lambda$. Let $\varphi$ and $\psi$ be bounded maps of $\mathbb R^n$ to itself that enlarge no distance by more than the factor $\varepsilon$, where $\lambda + \varepsilon < 1$ and $\varepsilon\,\|A^{-1}\| < 1$. Then $f = A + \varphi$ and $g = A + \psi$ are homeomorphisms, and there is exactly one $h = \mathrm{id} + u$ with a bounded $u$ and
$$h \circ f = g \circ h .$$
This $h$ is a homeomorphism.
:::

The theorem of Hartman and Grobman is the case $\psi = 0$, seen in a small ball. And the general case says something about the world outside of mathematics. Suppose that one knows a law only approximately, but knows that it differs from a hyperbolic linear map $A$ by a bounded map that changes slowly, as in the theorem. Then one knows the motion up to the names. That the values are nearly right is not enough: $\frac x2$ and $\frac x2 + \delta\sin\frac x\delta$ differ by at most $\delta$, but $0$ attracts for the first and is not stable for the second, with the multiplier $\frac32$.

::drills proof

## How good can the names be?

The dictionary is continuous. Can it be chosen so that it has derivatives? [If it has an invertible derivative at $0$](/read/dev.top.fixed.one-step-decides.half-and-sine), it keeps the eigenvalues, and that would be a good sign here, since $F$ and $A$ have the same ones.

But the resonance has not disappeared. In our example a change of names with an invertible derivative at $0$ can have one continuous derivative, but not two. In three dimensions even one is too many: for $(4x,\ 2y + 2xz,\ \frac z2)$, where $4 \cdot \frac12 = 2$, [no continuously differentiable change of names with an invertible derivative at $0$](/atom/top.hyperbolic-dynamics.false-smooth) makes the map linear.

So there is a ladder. *Continuous* names absorb everything if the map is continuously differentiable and the matrix hyperbolic. For *smooth* names a term that keeps step can be an obstacle, as in the two examples above. But [it need not be one][^need]. And take a function of one complex variable that is holomorphic near $0$ and keeps $0$, with a multiplier $\lambda$ for which $0 < |\lambda| \ne 1$. Then no power $\lambda^k$ with $k \ge 2$ equals $\lambda$, so no term keeps step, and the best thing happens: [in a holomorphic coordinate near $0$ the map becomes exactly the multiplication by $\lambda$](/read/dev.ana.complex-dynamics.koenigs.where-is-the-circle).

[^need]: Take $F(x, y, z) = (2x,\ 3y - x^2,\ 8z + 2xy + 2x^3)$. The term $2x^3$ keeps step with $z$, since $2^3 = 8$. Let $v = y + x^2$ and $w = z + xy$. In a step $v$ becomes $3y - x^2 + 4x^2 = 3v$, and $w$ becomes $8z + 2xy + 2x^3 + 2x\,(3y - x^2) = 8w$. So the new names $(x, v, w)$ make this step linear, and they are smooth in both directions. The change that removes the terms of degree two takes the cube away as well.

::drills resonance

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Near a fixed point with a hyperbolic matrix a continuously differentiable map is its linear part under other names, and the names are continuous.
- An eigenvalue on the unit circle, or the eigenvalue $0$, can spoil it. $x - x^3$ and $x^2$ show it.
- The dictionary is a fixed point of a contraction. What shrinks is computed forwards, what grows backwards.
- A term like $x^2$ beside $4y$, with $x$ doubled, keeps step. No twice continuously differentiable change of coordinates with an invertible derivative at $0$ removes it.
:::

## Problems

:::write remove proof | Remove a product
Let $F(x, y) = (2x,\ \frac y2 + xy)$. Look for new coordinates $x$ and $v = y\,(1 + cx)$, and find $c$ so that the terms with $xy$ disappear. Which terms are left? Could one continue?
+++ hint
$v$ becomes $\bigl(\frac y2 + xy\bigr)(1 + 2cx)$. Compare the coefficient of $xy$ with that of $\frac v2$.
+++
The new value is $\frac y2 + xy + cxy + 2cx^2y$, and $\frac v2 = \frac y2 + \frac c2xy$. The terms with $xy$ agree if $1 + c = \frac c2$, so $c = -2$. Then the new value is $\frac v2 - 4x^2y$. A term with $x^2y$ is left.

The linear part multiplies $x^ky$ by $2^k \cdot \frac12$. This is not $\frac12$ for $k \ge 1$, so none of these terms keeps step with $y$. If one adds $a\,x^ky$ to the coordinate, the difference between its new value and half its old one changes by
$$a\bigl(2^{k-1} - \tfrac12\bigr)x^ky + 2^ka\,x^{k+1}y .$$
For $k = 2$ the first part is $\frac32a\,x^2y$, and $a = \frac83$ cancels $-4x^2y$. A term with $x^3y$ comes in its place, which one removes with $k = 3$, and so on, one degree at a time. (That these infinitely many corrections together give a function has to be shown separately.)
:::

:::write shift proof | One dictionary by hand
Let $f(x) = 2x + \varphi(x)$ on the line, with a bounded continuous $\varphi$. Write down the bounded $u$ with $h(f(x)) = 2h(x)$ for $h = x + u(x)$ as a series.
+++ hint
Use $u(x) = \frac12\bigl(u(f(x)) + \varphi(x)\bigr)$ again and again.
+++
Insert the equation into itself:
$$u(x) = \tfrac12\varphi(x) + \tfrac14\varphi(f(x)) + \tfrac18\varphi(f^2(x)) + \cdots$$
The series converges, since $\varphi$ is bounded, and even uniformly, so $u$ is continuous. One checks $u(f(x)) = 2u(x) - \varphi(x)$ directly. So $h(f(x)) = 2x + \varphi(x) + 2u(x) - \varphi(x) = 2h(x)$. We have summed up the whole future of $x$, each error with its proper weight. (If $\varphi$ is only bounded and continuous, $h$ need not be one-to-one. It is a dictionary if $\varphi$ also changes slowly, as in the theorem.) The same sum decides [who comes in to a saddle](/read/dev.top.hyperbolic-dynamics.stable.who-comes-in).
:::

:::write no-circle proof | Nothing survives on the circle
Let $A$ be a real $n \times n$ matrix that has the eigenvalue $1$. Show that there are maps $F$ of $\mathbb R^n$ to itself with infinitely many derivatives and $DF(0) = A$, $F(0) = 0$, that are not conjugate to $A$ near $0$.
+++ hint
$A$ has fixed points other than $0$ in every ball. Take $F(x) = A(x) + $ something small that moves them all.
+++
Let $Aw = w$ with $w \ne 0$. The fixed points of $A$ form a subspace $U \ne \{0\}$. Choose a vector $e \ne 0$ that lies not in the image of $A - 1$; there is one, because $A - 1$ is not invertible. Let $q(x) = x_1^2 + \dots + x_n^2$ and $F(x) = Ax + q(x)\,e$. This is a polynomial in each coordinate, and $DF(0) = A$. If $F(x) = x$, then $(A - 1)x = -q(x)\,e$, and as $e$ is not in the image, this forces $q(x) = 0$ and $x = 0$. So $F$ has $0$ as its only fixed point, and $A$ has others in every ball around $0$. A homeomorphism that translates $F$ into $A$ near $0$ would carry fixed points to fixed points, in both directions.
:::

::problem x.top.fixed.in-step
