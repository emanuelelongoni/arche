---
id: dev.lin.spectral.infinite.one-entry-for-each-number
title: What remains of all this when the dimension is infinite?
status: draft
commission: the reading "what-remains-when-dimension-infinite" of the inquiry "spectral" in docs/proposals/levels (issue 1297)
checks: dev.lin.spectral.infinite.one-entry-for-each-number/checks/
mathematics: dev.lin.spectral.infinite.one-entry-for-each-number/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a diagonal matrix that never ends, with $1, \frac12, \frac13, \dots$ on the diagonal. It multiplies the entries of an endless list by these numbers. It has an eigenvector for each entry: the list with $1$ at one place and $0$ elsewhere.

Now take a continuous function $f$ on the interval from $0$ to $1$, and multiply it by the variable: $(Tf)(t) = t\,f(t)$. This looks like a diagonal matrix too, with one entry for each number $t$. Which functions are its eigenvectors?

If $tf(t) = \lambda f(t)$ for all $t$, then $(t - \lambda)f(t) = 0$. So $f(t) = 0$ for all $t$ except perhaps one. A continuous function with this property is $0$ there too. This operator has no eigenvector at all.

And yet it is its own adjoint: for $\langle f, g \rangle = \int_0^1 f(t)g(t)\,dt$ both $\langle Tf, g \rangle$ and $\langle f, Tg \rangle$ are $\int_0^1 t\,f(t)g(t)\,dt$. In finite dimension [this was enough][^finite] for a whole basis of perpendicular eigenvectors.

[^finite]: See [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse) A first eigenvector stands where $\langle Tv, v \rangle$ is largest on the unit vectors.

:::write guess line | Where does the proof stop?
In finite dimension one takes a unit vector $u$ at which $\langle Tu, u \rangle$ is largest. For the operator above $\langle Tf, f \rangle = \int_0^1 t\,f(t)^2\,dt$, and $f$ is a unit vector if $\int_0^1 f(t)^2\,dt = 1$. How large can the first integral become? For which $f$?
:::

## How large can it become?

:::pause
Let $f$ be continuous with $\int_0^1 f^2\,dt = 1$. Show that $\int_0^1 t f^2\,dt < 1$. How near to $1$ can it come?
+++
The difference is $\int_0^1 (1 - t)f^2\,dt$. The function under the integral is nowhere negative and not always $0$, so the difference is larger than $0$. But if $f$ is $0$ except on a short interval at the end, from $1 - \varepsilon$ to $1$, then $\int_0^1 tf^2\,dt \ge 1 - \varepsilon$. So one comes as near to $1$ as one likes, and never reaches it.
:::

Try it with a function of your own.

::live lin-spectral/near-one show=largest

In finite dimension every sequence of unit vectors has a *subsequence*, infinitely many of its members in their order, that tends to a unit vector. This is why a largest value is reached. Here it fails, and for endless lists too: let $e_n$ be the list with $1$ at the place $n$ and $0$ elsewhere. If one measures as in finite dimension, any two of these lists have the distance $\sqrt{1^2 + 1^2}$, so no subsequence tends to anything.

So one must ask of every proof where it used the dimension, and what can take its place. The first answer is a space without gaps.

A *Hilbert space* is a vector space over $K = \mathbb{R}$ or $\mathbb{C}$ with an inner product, in which every [Cauchy sequence][^cauchy] has a limit. Every inner product space of finite dimension is one. The most important other one is $\ell^2$. It consists of all lists $x = (x_0, x_1, x_2, \dots)$ for which $\sum |x_i|^2$ is finite, with $\langle x, y \rangle = \sum x_i\overline{y_i}$. For functions on an interval there is [$L^2$][^l2].

:::aloud
$\ell^2$ | little l two
$L^2$ | L two
:::

[^cauchy]: A sequence whose members come as near to each other as one likes, if one goes far enough. See [What can be said with distances alone?](/read/dev.ana.near.limits.distances-alone)

[^l2]: The continuous functions with $\int f\bar g$ have gaps. The space $L^2$ fills them, as the real numbers fill the gaps between the fractions. Its members are functions with a finite $\int |f|^2$, and two of them count as equal if $\int |f - g|^2 = 0$. See [Can what is missing be added?](/read/dev.ana.near.completion.the-horizon)

:::atom ana.hilbert.false-eigenvalue | Has every self-adjoint operator an eigenvalue?
Every bounded self-adjoint operator on a Hilbert space different from $0$ has an eigenvalue.
:::

This is false. (An operator $T$ is [*bounded*][^bounded] if there is a number $c$ with $\|Tx\| \le c\|x\|$ for all $x$. The least such $c$ is called $\|T\|$.) On $L^2$ of the interval from $0$ to $1$ multiplication by $t$ is bounded and self-adjoint, and it has no eigenvalue: if $tf = \lambda f$, then $f$ is $0$ except at one point and on a set without length. So $\int |f|^2 = 0$, and $f$ counts as $0$. A space without gaps is not enough for eigenvectors. But it is enough for much else.

[^bounded]: For linear maps bounded is the same as continuous. See [When is a linear map continuous?](/read/dev.ana.operators.bounded.hairs-breadth)

## Without gaps there is a nearest point

In finite dimension the point of a subspace nearest to $x$ is calculated with an orthonormal basis. [Without a finite basis][^shadow] there may be no nearest point. Suppose now that the subspace $M$ is *closed*: limits of sequences in $M$ lie in $M$.

[^shadow]: The lists with only finitely many entries other than $0$ form a subspace of $\ell^2$. In it no point is nearest to $(1, \frac12, \frac14, \dots)$. See [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

There are always points of $M$ that are [almost as near as possible][^almost]. The question is whether they come together. An old identity decides it: in a parallelogram the squares of the two diagonals add up to those of the four sides.

[^almost]: ![almost-nearest]
  Two points $y$ and $z$ of $M$ at almost the same distance from $x$, and the middle between them. If $y$ and $z$ are far apart, the middle is clearly nearer to $x$.

:::pause
Let $d$ be the greatest lower bound of the distances from $x$ to points of $M$. Let $y, z \in M$ with $\|x - y\|^2 \le d^2 + \varepsilon$ and $\|x - z\|^2 \le d^2 + \varepsilon$. How far apart can $y$ and $z$ be?
+++
Take the parallelogram with the sides $x - y$ and $x - z$. Its diagonals are $y - z$, up to the sign, and $2x - (y + z)$. So

$$\begin{aligned} \|y - z\|^2 = {} & 2\|x - y\|^2 + 2\|x - z\|^2 \\ & - 4\left\|x - \tfrac{y + z}{2}\right\|^2 . \end{aligned}$$

The middle $\frac{y + z}{2}$ lies in $M$, so the last norm is at least $d$. This gives $\|y - z\|^2 \le 4\varepsilon$. *Two points that are both almost nearest are near to each other.*
:::

So better and better points form a Cauchy sequence. In a Hilbert space it has a limit, and the limit lies in $M$, because $M$ is closed. No basis was needed, and no subsequence had to be chosen.

:::atom ana.measure.projection | The nearest point in a Hilbert space
Let $H$ be a Hilbert space.

(a) Let $C \subseteq H$ be closed, convex and not empty, and $x \in H$. Then there is exactly one $c \in C$ with $\|x - c\| \le \|x - y\|$ for all $y \in C$.

(b) Let $M \subseteq H$ be a closed subspace, and let $M^\perp$ consist of all vectors that are perpendicular to all of $M$. Every $x \in H$ has exactly one decomposition $x = m + n$ with $m \in M$ and $n \in M^\perp$.
:::

*Convex* means that the segment between two points of $C$ lies in $C$. Only the middle was used. In (b) $m$ is the nearest point. Why $x - m$ is perpendicular to $M$ you can show yourself, further down.

The next thing to save is the adjoint. In finite dimension every linear map to the numbers is the product with one vector.

:::pause
Let $f \colon H \to K$ be linear, continuous and not $0$. Which vectors can possibly satisfy $f(x) = \langle x, u \rangle$ for all $x$? Why is there one?
+++
$u$ must be perpendicular to all $x$ with $f(x) = 0$. These form a closed subspace $M \ne H$, because $f$ is continuous. By (b) there is $n \ne 0$ perpendicular to $M$, and $f(n) \ne 0$. Each $x$ is $\frac{f(x)}{f(n)}n$ plus a vector of $M$. So $\langle x, n \rangle = \frac{f(x)}{f(n)}\|n\|^2$, and $u = \frac{\overline{f(n)}}{\|n\|^2}n$ is such a vector. There is only one: if $u'$ is another, $u - u'$ is perpendicular to all $x$, also to itself.
:::

:::atom ana.measure.riesz | Functionals on a Hilbert space
Let $H$ be a Hilbert space and $f \colon H \to K$ linear and continuous. Then there is exactly one $u \in H$ with $f(x) = \langle x, u \rangle$ for all $x \in H$.
:::

So every bounded operator $T$ has an adjoint: $x \mapsto \langle Tx, w \rangle$ is linear and continuous, and $T^*w$ is the vector that gives it. With gaps it can fail. [An example][^gap] stands in the margin.

[^gap]: On the lists with only finitely many entries other than $0$ let $Tx = (\sum_i \frac{x_i}{3^i}, 0, 0, \dots)$. If $T$ had an adjoint, $T^*e_0$ would have to be $(1, \frac13, \frac19, \dots)$. But this list is not in the space.

::drills gaps

## Almost finite

Now to the eigenvectors. Compare the two operators of the beginning. The entries $1, \frac12, \frac13, \dots$ tend to $0$. If one keeps the first $k$ and replaces all others by $0$, for a large $k$, one changes the operator very little.

:::pause
Let $T$ multiply the entries of $x \in \ell^2$ by $1, \frac12, \frac13, \dots$, and let $T_k$ do the same with the first $k$ entries and replace the others by $0$. How large is $\|Tx - T_kx\|$ at most?
+++
$\|Tx - T_kx\|^2 = \sum_{i \ge k} \frac{|x_i|^2}{(i + 1)^2} \le \frac{\|x\|^2}{(k + 1)^2}$. So $\|T - T_k\| \le \frac{1}{k + 1}$. And $T_k$ has an image of finite dimension.
:::

An operator is called [*compact*][^compact] if it sends every bounded sequence to a sequence with a convergent subsequence. Such an operator is bounded. On a Hilbert space these are exactly the operators that can be approximated like this: for every $\varepsilon > 0$ there is a bounded operator $F$ with an image of finite dimension and $\|T - F\| < \varepsilon$. They are almost of finite rank.

[^compact]: A diagonal operator on $\ell^2$ with the bounded entries $a_0, a_1, \dots$ is compact exactly if the $a_i$ tend to $0$. If infinitely many satisfy $|a_i| \ge \varepsilon$, then for these $i$ any two of the vectors $a_ie_i$ have at least the distance $\varepsilon\sqrt2$.

In finite dimension every sequence of unit vectors had a convergent subsequence, whatever the operator was. Now it need not have one, and the operator makes up for it.

:::pause
Let $T$ be self-adjoint, $m = \|T\| > 0$, and $\|x_n\| = 1$ with $\|Tx_n\| \to m$. Expand $\|T^2x_n - m^2x_n\|^2$. What does it tend to?
+++
It is $\|T^2x_n\|^2 - 2m^2\langle T^2x_n, x_n \rangle + m^4$. Here $\langle T^2x_n, x_n \rangle = \|Tx_n\|^2$, and $\|T^2x_n\| \le m\|Tx_n\|$. So it is at most $m^4 - m^2\|Tx_n\|^2$, and this tends to $0$. *Where $T$ almost reaches its largest stretch, $T^2$ almost multiplies by $m^2$.*
:::

This holds for every bounded self-adjoint operator, also for multiplication by $t$. If $T$ is compact, $Tx_n$ has a convergent subsequence. Along it $T^2x_n$ converges too, and so does $x_n$. The limit $x$ is a unit vector with $T^2x = m^2x$, that is, $(T - m)(Tx + mx) = 0$. So either $Tx = -mx$, and $x$ is an eigenvector for $-m$, or $Tx + mx$ is one for $m$. A first eigenvector is found.

:::atom ana.hilbert.spectral | The spectral theorem for compact operators
Let $T$ be a compact operator on a Hilbert space $H$ with $\langle Tx, y \rangle = \langle x, Ty \rangle$ for all $x, y$. There are a finite or infinite orthonormal sequence $e_1, e_2, \dots$ and real numbers $\lambda_n \ne 0$ with

$$Tx = \sum_n \lambda_n\langle x, e_n \rangle e_n \qquad \text{for all } x \in H .$$

If the sequence is infinite, then $\lambda_n \to 0$. So the $e_n$ are eigenvectors, the kernel of $T$ consists of the vectors perpendicular to all $e_n$, and every eigenvalue different from $0$ has an eigenspace of finite dimension.
:::

The rest goes almost as before. $T$ keeps the space perpendicular to the eigenvectors already found, and there it is compact and self-adjoint again. So take there, each time, a unit eigenvector $e_n$ whose $|\lambda_n|$ is the norm of $T$ on what is left. If $T$ is $0$ on what is left, we stop. (For $T = 0$ the sequence is empty.)

What is new is that this may never stop. Could it then go on for ever and still miss something?

:::pause
Suppose that it never stops. Why do the $\lambda_n$ tend to $0$? And why is $T$ then $0$ on every vector that is perpendicular to all $e_n$?
+++
Otherwise $|\lambda_n| \ge \varepsilon$ for some $\varepsilon > 0$ and infinitely many $n$. For these $n$ any two of the vectors $Te_n = \lambda_ne_n$ have at least the distance $\varepsilon\sqrt2$, so they have no convergent subsequence. But $T$ is compact.

On the vectors perpendicular to all $e_n$ the norm of $T$ is at most each $|\lambda_n|$. So it is $0$.
:::

The formula follows in the same way: if one subtracts from $x$ its shadow on the first $n$ eigenvectors, $T$ sends the rest to a vector of length at most $|\lambda_{n+1}|\,\|x\|$.

::proofs what-replaces-what

::drills compact

## What takes the place of an eigenvector?

Multiplication by $t$ is not compact. But it is not without a trace of eigenvectors. For every $\lambda$ between $0$ and $1$ take a function that is $0$ outside a short interval around $\lambda$, with $\int |f|^2 = 1$. If the interval has the length $\varepsilon$, then $\|Tf - \lambda f\| \le \varepsilon$. So $f$ is *almost* an eigenvector, and one can come as near as one likes. For a bounded self-adjoint operator the numbers for which this is possible form the *spectrum*. In finite dimension it is the set of the eigenvalues. Here it is the interval from $0$ to $1$: if $\lambda$ has the distance $\delta > 0$ from it, then $\|Tf - \lambda f\| \ge \delta\|f\|$. The spectral theorem for all bounded self-adjoint operators says that each of them is, seen in the right way, a multiplication by a function. This is where the word "spectrum" meets [the light of a glowing gas][^star].

::live lin-spectral/near-one show=almost

[^star]: In quantum mechanics the energy of an atom is a self-adjoint operator. (It is not bounded, and needs a wider definition.) The single lines in the light of hydrogen belong to differences of its eigenvalues. The electrons that have left the atom can have any positive energy, and these energies are spectrum without eigenvalues.

:::write whole-proof proof | A nearest point without a basis
Let $H$ be a Hilbert space, $M$ a closed subspace, $x \in H$, and $d$ the greatest lower bound of $\|x - y\|$ for $y \in M$. Prove without looking back:

(a) If $y, z \in M$ satisfy $\|x - y\|^2 \le d^2 + \varepsilon$ and $\|x - z\|^2 \le d^2 + \varepsilon$, then $\|y - z\|^2 \le 4\varepsilon$.

(b) There is exactly one $m \in M$ with $\|x - m\| = d$.

(c) $x - m$ is perpendicular to $M$.

(You may use that $\|a + b\|^2 + \|a - b\|^2 = 2\|a\|^2 + 2\|b\|^2$.)
+++ hint
(a) Put $a = x - y$ and $b = x - z$. Where does $\frac{y + z}{2}$ lie? (c) For a unit vector $u \in M$ compare $m$ with $m + \lambda u$, where $\lambda = \langle x - m, u \rangle$.
+++
(a) $a - b = z - y$, and $a + b = 2\left(x - \frac{y + z}{2}\right)$. Since $\frac{y + z}{2}$ lies in $M$, $\|a + b\|^2 \ge 4d^2$. So $\|y - z\|^2 \le 2(d^2 + \varepsilon) + 2(d^2 + \varepsilon) - 4d^2 = 4\varepsilon$.

(b) For each $n \ge 1$ choose $y_n \in M$ with $\|x - y_n\|^2 \le d^2 + \frac1n$. By (a) $\|y_n - y_k\|^2 \le \frac4n$ for $k \ge n$. So this is a Cauchy sequence. It has a limit $m$ in $H$, and $m \in M$, because $M$ is closed. The norm is continuous, so $\|x - m\| = d$. If $m'$ has the same property, (a) with $\varepsilon = 0$ gives $m = m'$.

(c) Let $u \in M$ be a unit vector, $n = x - m$ and $\lambda = \langle n, u \rangle$. Then $\|n - \lambda u\|^2 = \|n\|^2 - |\lambda|^2$. But $m + \lambda u$ lies in $M$, so this is at least $d^2 = \|n\|^2$. So $\lambda = 0$.
:::

:::recall guess
This was your guess about the largest value:
:::

The values come as near to $1$ as one likes, for functions that are $0$ except near $t = 1$. But no function reaches $1$. The proof in finite dimension stops at its first step, "take a unit vector at which the value is largest".

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A Hilbert space is an inner product space without gaps: every Cauchy sequence has a limit.
- In it every closed subspace has a point nearest to a given one, and every continuous linear map to the numbers is the product with one vector. So bounded operators have adjoints.
- A bounded self-adjoint operator may have no eigenvector. Multiplication by $t$ on an interval is an example.
- A compact self-adjoint operator has perpendicular unit eigenvectors $e_n$ with eigenvalues $\lambda_n \ne 0$ so that $Tx$ is always the sum of the $\lambda_n\langle x, e_n \rangle e_n$. If there are infinitely many, the $\lambda_n$ tend to $0$.
:::

## Problems

:::write string proof | A string and the odd squares
A string is held at $0$ and at $\pi$. If it is pulled down with the force $f(x)$ at the place $x$, it takes a shape $g$ with $-g'' = f$ and $g(0) = g(\pi) = 0$ (in suitable units). For continuous $f$ let $(Kf)(x) = \int_0^\pi k(x, y)f(y)\,dy$ with $k(x, y) = \frac{x(\pi - y)}{\pi}$ for $x \le y$ and $k(x, y) = \frac{y(\pi - x)}{\pi}$ for $x \ge y$.

(a) Show that $g = Kf$ is the only shape for the force $f$, and that $K$ is self-adjoint for $\langle f, g \rangle = \int_0^\pi fg\,dx$.

(b) Find the eigenvectors of $K$ and their eigenvalues.

(c) $K$ is a compact operator on $L^2$ of the interval, and its kernel is $\{0\}$. (You may use both, and that the eigenvectors in $L^2$ are the ones from (b).) Conclude that $\int_0^\pi f^2\,dx = \frac2\pi\sum_{n \ge 1}\left(\int_0^\pi f(x)\sin nx\,dx\right)^2$.

(d) Take $f = 1$. What do you get?
+++ hint
(a) Write $Kf$ as a sum of two integrals, from $0$ to $x$ and from $x$ to $\pi$, and differentiate twice. (b) Which functions satisfy $-g'' = \mu g$ and $g(0) = g(\pi) = 0$?
+++
(a) $g(x) = \frac{\pi - x}{\pi}\int_0^x yf(y)\,dy + \frac x\pi\int_x^\pi (\pi - y)f(y)\,dy$. This is $0$ at both ends. In the derivative the terms from the limits of the integrals cancel: $g'(x) = -\frac1\pi\int_0^x yf(y)\,dy + \frac1\pi\int_x^\pi (\pi - y)f(y)\,dy$. Once more: $g''(x) = -\frac1\pi xf(x) - \frac1\pi(\pi - x)f(x) = -f(x)$. Two shapes for the same $f$ differ by a function with second derivative $0$ that is $0$ at both ends, so they are equal. And $K$ is self-adjoint because $k(x, y) = k(y, x)$.

(b) Let $Kf = \lambda f$ with $f \ne 0$. By (a) $f = -(Kf)'' = -\lambda f''$. So $\lambda \ne 0$, $-f'' = \frac1\lambda f$, and $f$ is $0$ at both ends. Then $\frac1\lambda\int f^2 = -\int f''f = \int f'^2 > 0$. So $\frac1\lambda = \mu^2$ with $\mu > 0$, and $f$ is a combination of $\cos\mu x$ and $\sin\mu x$. From $f(0) = 0$ follows that $f$ is a multiple of $\sin\mu x$, and from $f(\pi) = 0$ that $\mu$ is a whole number $n \ge 1$. Conversely $\frac1{n^2}\sin nx$ is a shape for the force $\sin nx$, and by (a) it is the only one. So the eigenvectors are the multiples of $\sin nx$ other than $0$, with the eigenvalues $\frac1{n^2}$. They tend to $0$, as they should.

(c) Eigenvectors for different eigenvalues are perpendicular, and $\int_0^\pi \sin^2nx\,dx = \frac\pi2$. So the vectors $e_n = \sqrt{\frac2\pi}\sin nx$ are orthonormal. By the theorem a vector perpendicular to all of them lies in the kernel of $K$, so it is $0$. Let $M$ be the space of all combinations of the $e_n$ with their limits. It is closed, and only $0$ is perpendicular to it, so it is the whole space. The sum of the first $n$ terms $\langle f, e_i \rangle e_i$ is the point nearest to $f$ among the combinations of $e_1, \dots, e_n$. So these sums tend to $f$, and $\|f\|^2 = \sum\langle f, e_n \rangle^2$. This is the formula.

(d) $\int_0^\pi \sin nx\,dx$ is $\frac2n$ for odd $n$ and $0$ for even $n$. So $\pi = \frac2\pi\left(\frac4{1} + \frac4{9} + \frac4{25} + \dots\right)$, that is, $1 + \frac19 + \frac1{25} + \frac1{49} + \dots = \frac{\pi^2}8$. *The tones of a string add up the reciprocals of the odd squares.*

The even squares give a quarter of the sum over all squares. So the sum of all $\frac1{n^2}$ is $\frac43 \cdot \frac{\pi^2}8 = \frac{\pi^2}6$. Now calculate $\int_0^\pi k(x, x)\,dx$, the "sum of the diagonal" of $K$. It is $\frac{\pi^2}6$ too, as the trace of a matrix is the sum of its eigenvalues.
:::

:::write shift proof | Pushing lists
On $\ell^2$ over $\mathbb{C}$ let $S(x_0, x_1, x_2, \dots) = (0, x_0, x_1, \dots)$.

(a) Find $S^*$. Calculate $S^*S$ and $SS^*$.

(b) Show that $S$ has no eigenvector.

(c) Which numbers are eigenvalues of $S^*$?

(d) In finite dimension $\lambda$ is an eigenvalue of an operator exactly if $\overline\lambda$ is one of its adjoint. Which fact about finite dimension does $S - \lambda$ violate?
+++ hint
(c) Which lists satisfy $x_{i+1} = \lambda x_i$ for all $i$? When do they lie in $\ell^2$?
+++
(a) $\langle Sx, y \rangle = \sum x_i\overline{y_{i+1}}$. So $S^*y = (y_1, y_2, \dots)$. $S^*S = 1$, but $SS^*$ replaces the first entry by $0$.

(b) Let $Sx = \lambda x$. For $\lambda = 0$ we get $x = 0$, since $S$ keeps lengths. For $\lambda \ne 0$ the first entries give $\lambda x_0 = 0$, so $x_0 = 0$. Then $\lambda x_1 = x_0 = 0$, and so on. So $x = 0$.

(c) $S^*x = \lambda x$ says $x_{i+1} = \lambda x_i$, so $x = x_0(1, \lambda, \lambda^2, \dots)$. For $x_0 \ne 0$ this lies in $\ell^2$ exactly if $|\lambda| < 1$. So the eigenvalues are all complex numbers with an absolute value smaller than $1$.

(d) In finite dimension an operator that is injective is also surjective, and an operator and its adjoint have the same rank. $S - \lambda$ is injective, but for $|\lambda| < 1$ it is not surjective: its image is perpendicular to an eigenvector of $S^*$ for $\overline\lambda$. *What an operator forgets and what it misses need not have the same size any more.*
:::

:::write dense proof | Perpendicular twice
Let $H$ be a Hilbert space and $U$ a subspace.

(a) Show that $U^\perp$ is closed, and that it does not change if one adds to $U$ all limits of sequences in $U$.

(b) Let $\overline U$ be $U$ together with all these limits. Show that $(U^\perp)^\perp = \overline U$.

(c) In $\ell^2$ let $U$ consist of the lists with only finitely many entries other than $0$ whose entries have the sum $0$. Find $U^\perp$. What does (b) say, for example about the list $(1, 0, 0, \dots)$?
+++ hint
(b) Use the theorem on nearest points for $\overline U$. (c) Which lists are perpendicular to $e_i - e_j$?
+++
(a) If $y_n \to y$ and $\langle y_n, u \rangle = 0$, then $\langle y, u \rangle = 0$, because the product is continuous. So $U^\perp$ is closed. In the same way, a vector that is perpendicular to $U$ is perpendicular to all limits.

(b) $\overline U$ is a subspace, since sums and multiples of limits are limits. It is closed: if $x_n \in \overline U$ tend to $x$, choose $u_n \in U$ with $\|x_n - u_n\| \le \frac1n$, and then $u_n$ tends to $x$. Each of its vectors is perpendicular to $\overline U^\perp = U^\perp$, so $\overline U \subseteq (U^\perp)^\perp$. Conversely let $x \in (U^\perp)^\perp$, and write $x = m + n$ with $m \in \overline U$ and $n \in \overline U^\perp = U^\perp$. Then $0 = \langle x, n \rangle = \langle m, n \rangle + \|n\|^2 = \|n\|^2$. So $x = m$.

(c) $U$ contains all $e_i - e_j$. So a list perpendicular to $U$ has all entries equal, and in $\ell^2$ this is only the list $0$. So $U^\perp = \{0\}$, and by (b) every list is a limit of lists in $U$, also $(1, 0, 0, \dots)$, whose sum is $1$. Indeed, let $u_n$ have the first entry $1$ and then $n$ entries $-\frac1n$. Its distance from $(1, 0, 0, \dots)$ is $\sqrt{n \cdot \frac1{n^2}} = \frac1{\sqrt n}$.

*In finite dimension $(U^\perp)^\perp = U$. Now one gets $U$ with its gaps filled.*
:::
