---
id: dev.ana.complex.argument.dog-on-a-leash
title: How does an integral count zeros?
status: draft
commission: the reading "how-integral-count-zeros" of the inquiry "residues" in docs/proposals/levels, issue 1634, by the rules of docs/commissions/first-readings/README.md
checks: dev.ana.complex.argument.dog-on-a-leash/checks/
mathematics: dev.ana.complex.argument.dog-on-a-leash/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: no
---

Somebody walks in the park, with a dog on a leash. There is [a lamp post][^park]. The leash may become longer and shorter, but it is always shorter than the distance from the walker to the post. At the end both are back where they began. The walker has gone round the post three times.

[^park]: ![park]
  The post, one round of the walker (dark), the dog (red) and some positions of the leash.

:::write guess line
How often has the dog gone round the post? Can it have run round more often than the walker, or less often?
:::

And here is a question that seems to have nothing to do with it. The equation $z^5 + 3z + 1 = 0$ has five complex roots, and [no formula with roots of numbers][^radicals] gives them. How many of them are less than $1$ away from $0$? The answer is: exactly one. One can see it without computing any root, and the dog helps.

[^radicals]: This is a fact from algebra: only the operations of arithmetic and roots of any degree are allowed, beginning with whole numbers. We only quote it, and we do not need it.

## Look from the walker

Put the post at $0$ and take the plane as the complex numbers. At some moment let the walker be at $w$ and the dog at $w + l$. The number $l$ is the leash, and $|l| < |w|$.

Neither of them ever stands at $0$. So we can follow the direction in which each of them is seen from the post. The angle changes continuously. At the end the direction is the old one, so the angle has changed by a [whole number of turns][^follow].

[^follow]: Each turn to the left counts $+1$, each turn to the right $-1$. That one can follow the angle along every path that avoids $0$ is a small theorem of its own. [How can an integral take only whole numbers as values?](/read/dev.ana.complex.winding.never-a-half)

:::pause
The angle of a product is the sum of the angles. Compare the two directions by looking at $\dfrac{w + l}w$. Where in the plane does this number lie?
+++
It is $1 + \frac lw$, and $\bigl|\frac lw\bigr| < 1$. So it lies [in the disc][^half] with the centre $1$ and the radius $1$. This disc does not contain $0$. It lies in the right half plane. So the angle between the two directions is always less than a quarter of a turn.
:::

[^half]: ![half]
  The quotient stays in the disc. Seen from $0$, the disc lies between straight up and straight down.

:::recall guess
Exactly three times. The dog's angle is the walker's angle plus a number between $-\frac14$ and $\frac14$ of a turn. At the end this number is the same as at the beginning, so both angles have changed by the same amount. On the way the dog may run small circles as it likes. It cannot run round the post on its own.
:::

## What the values do

Now let $f$ be holomorphic on an open set that contains a closed disc, and not $0$ at the edge. Let $z$ walk once round the edge, counterclockwise. Watch $f(z)$. It moves about in the plane, avoids $0$, and comes back. How often does it go round $0$?

Take first $f(z) = z^m$ and a disc around $0$. If $z$ goes round once, $z^m$ goes round $m$ times. Now take $f(z) = z - a$. This is the arrow from $a$ to $z$.

:::pause
How often does $z - a$ go round $0$, if $a$ is inside the disc? If $a$ is outside? And what about $(z - a)^2(z - b)$ with $a$ inside and $b$ outside?
+++
Seen from a point inside, one walks once round the edge: $1$. Seen from a point outside, one goes to and fro: $0$. For a product the angles add up, so the turns add up, too. We get $2 \cdot 1 + 0 = 2$.
:::

So for a product of finitely many factors $z - a$ and a constant that is not $0$, if none of the zeros lies on the edge, the number of turns is [the number of zeros in the disc][^values], each counted with its order. One need not go in. It is enough to walk along the edge and watch.

::live ana-complex/zeros

[^values]: ![values]
  Left, a disc and the three zeros of $f(z) = z^3 + 0.3z + 0.25$. Right, the way of $f(z)$ while $z$ goes once round the edge. It goes three times round $0$.

Does this hold for all holomorphic functions? In general they are not products of finitely many factors $z - a$, and that every polynomial is one we do not know yet. So we need another way to turn products into sums, and one that looks at each zero by itself.

:::pause
Let $f = gh$. What is $\dfrac{f'}f$? And what is it near a zero $a$ of order $m$, where $f(z) = (z - a)^mg(z)$ with $g(a) \ne 0$?
+++
$\frac{f'}f = \frac{g'h + gh'}{gh} = \frac{g'}g + \frac{h'}h$. So near $a$

$$\frac{f'(z)}{f(z)} = \frac m{z - a} + \frac{g'(z)}{g(z)} ,$$

and the last term is holomorphic near $a$. So the quotient has [a pole of order $1$][^residue] at $a$, and the residue is the order $m$ of the zero.
:::

[^residue]: A small round trip about a pole, once counterclockwise and with no other pole inside, costs $2\pi i$ times the residue, the coefficient of $\frac1{z - a}$. [What happens near a hole?](/read/dev.ana.complex.removable.mended-by-a-square)

:::atom ana.complex.argument | Counting without going in
Let $f$ be holomorphic on an open set that contains a closed disc, without zeros at the edge. Then $f$ has only finitely many zeros in the disc. Let $N$ be their number, where a zero of order $m$ counts $m$ times. Then

$$N = \frac1{2\pi i}\int\frac{f'(z)}{f(z)}\,dz ,$$

once round the edge, counterclockwise.
:::

This is the residue theorem, and nothing more. But it is strange. An integral is a sum of very many small parts, and it could be any number. Here it is always whole.

And it counts the turns. While $z$ takes the step $dz$, the value $w = f(z)$ takes the step $dw = f'(z)\,dz$. So the integral is $\int\frac{dw}w$ along the way of the values, and this [adds up the changes of the angle][^angle].

[^angle]: If $w = re^{i\varphi}$, then $\frac{dw}w = \frac{dr}r + i\,d\varphi$. The first part adds up to $0$, because at the end $r$ is the old one. The second adds up to $2\pi i$ times the number of turns.

::drills count

## The dog is a theorem

Let $f(z)$ be the walker and $f(z) + g(z)$ the dog. The leash is $g(z)$.

:::atom ana.complex.rouche | Rouché's theorem
Let $f$ and $g$ be holomorphic on an open set that contains a closed disc, and let

$$|g(z)| < |f(z)| \qquad\text{for all } z \text{ at the edge.}$$

Then $f$ and $f + g$ have the same number of zeros in the disc, counted with their orders.
:::

We have already proved it: both go round $0$ equally often, and the turns count the zeros. There is a second proof, and it has an idea that is useful in many places.

:::write whole proof | A whole number cannot change a little
For $0 \le t \le 1$ let $N(t)$ be the number of zeros of $f + tg$ in the disc. So the dog starts beside the walker, and the leash grows. Show that $N(0) = N(1)$.
+++ hint
Write $N(t)$ as an integral. How does it depend on $t$?
+++
At the edge $|f + tg| \ge |f| - |g| > 0$, so no $f + tg$ has a zero there, and

$$N(t) = \frac1{2\pi i}\int\frac{f'(z) + tg'(z)}{f(z) + tg(z)}\,dz .$$

The denominator stays away from $0$, because $|f| - |g|$ has a positive least value on the circle. So the integrand depends continuously on $z$ and $t$, and the integral depends continuously on $t$. But $N(t)$ is a whole number. [A continuous function on an interval with whole values is constant](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran), since it takes every value between two of its values.
:::

::proofs two-proofs

::live ana-complex/zeros show=leash

How does one use the theorem? One needs a part of the function that is larger than all the rest together, along the whole edge.

:::pause
Is it enough that $g$ is much smaller than $f$ inside the disc, say at the centre? Try $f(z) = 1$ and $g(z) = -4z^2$ on $|z| \le 1$.
+++
At the centre $g$ is $0$ and $f$ is $1$. But at the edge $|g| = 4$. There $g$ wins. So the sum $1 - 4z^2$ has two zeros in the disc, like $-4z^2$, whose zero $0$ counts twice. They are $\frac12$ and $-\frac12$. But $f$ has none. Only the edge decides, and all of it.
:::

:::write five short | The five roots
How many roots of $p(z) = z^5 + 3z + 1$ lie in $|z| < 1$? How many in $1 < |z| < 2$?
+++ hint
Which term is the largest on $|z| = 1$? Which on $|z| = 2$?
+++
On $|z| = 1$ we have $|3z| = 3$, and the rest is at most $1 + 1 = 2$. So $p$ has as many zeros in the disc as $3z$, that is one, and none on the circle. On $|z| = 2$ we have $|z^5| = 32$, and the rest is at most $6 + 1 = 7$. So all five roots lie in $|z| < 2$, like the five of $z^5$. Hence there are four in the ring.
:::

On a very large circle the highest power wins against all others. Take a polynomial of degree $n \ge 1$, and divide it by its leading coefficient. This changes neither the zeros nor their orders. Let $C$ be the sum of the absolute values of the other coefficients. For $|z| \ge 1$ the lower terms together are at most $C|z|^{n - 1}$, and for $|z| > C$ this is less than $|z^n|$. So on every circle $|z| = R$ with $R$ larger than $1$ and $C$ the walker $z^n$ wins. There are $n$ zeros inside, counted with their orders, and none farther out.

This is the fundamental theorem of algebra. We have not used it on the way: to show that $\frac{f'}f$ counts the zeros, it was not necessary to factor $f$ completely.

::drills rouche

## Zeros do not vanish

What happens to the zeros of a function if one changes the function a little? On the line they can vanish. The functions $x^2 + \frac1n$ have no zero, and they tend to $x^2$, which has one.

:::pause
Where are the zeros of $z^2 + \frac1n$ in the plane? What do they do for $n \to \infty$?
+++
They are $\pm\frac i{\sqrt n}$, and they come together at $0$. The zero of $z^2$ has the order $2$, and it is the limit of two zeros. On the line one only saw that they were not there.
:::

In the plane this is so in general.

:::atom ana.conformal.hurwitz | Hurwitz' theorem
Let $U$ be an open connected set in the plane. Let the holomorphic functions $f_1, f_2, \dots$ on $U$ tend to $f$, uniformly on every closed disc in $U$.

1. If $f$ is not the constant $0$ and $f(a) = 0$, then for every $\varepsilon > 0$ and all large $n$ the function $f_n$ has a zero $z$ with $|z - a| < \varepsilon$.
2. If every $f_n$ takes different values at different points, then so does $f$, or $f$ is constant.
:::

:::write hurwitz proof | The dog follows closely
Prove the first part.
+++ hint
The limit $f$ is [holomorphic, too](/atom/ana.complex.morera), because the convergence is uniform on every closed disc in $U$. So [the zeros of $f$ do not crowd at $a$.](/read/dev.ana.complex.identity.halving-each-time) So there is a small circle around $a$ on which $f$ is not $0$. Who is the walker, who is the dog?
+++
As a uniform limit on every closed disc in $U$, $f$ is holomorphic. So its zeros do not crowd at $a$. Choose a circle around $a$ with a radius less than $\varepsilon$, such that it lies in $U$ with its inside, and $f$ has no zero on it. Then $|f|$ has a positive least value $q$ on the circle. For large $n$ we have $|f_n - f| < q$ there. So $f_n = f + (f_n - f)$ has as many zeros inside as $f$, and that is at least one.
:::

For the second part suppose that $f(a) = f(b)$ with $a \ne b$, and that $f$ is not constant. The functions $f_n - f_n(a)$ tend to $f - f(a)$, which is $0$ at $b$. So for large $n$ the function $f_n - f_n(a)$ has a zero near $b$, away from $a$. Then $f_n$ takes the value $f_n(a)$ twice.

:::pause
Let $f_n(z) = 1 + z + \frac{z^2}2 + \dots + \frac{z^n}{n!}$. This polynomial has $n$ zeros. The limit $e^z$ has none. Where do the zeros go?
+++
They run away to infinity. Take a disc $|z| \le R$. At its edge $|e^z| \ge e^{-R}$. For large $n$ the difference $|f_n - e^z|$ is smaller than this. So $f_n$ has as many zeros in the disc as $e^z$, none. This holds for every $R$, if $n$ is large enough.
:::

::drills near

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let $f$ be holomorphic on an open set that contains a closed disc, and not $0$ at the edge. While $z$ goes once round the edge, counterclockwise, $f(z)$ goes round $0$ as often as there are zeros inside, counted with their orders.
- The quotient $\frac{f'}f$ turns products into sums, and orders of zeros into residues.
- Look for the holomorphic term that wins along the whole edge. The rest, holomorphic too, is a leash that is too short to change the number of zeros.
- A whole number that depends continuously on a parameter in an interval does not change. So deform the problem to an easy one.
- If a holomorphic function is not the constant $0$ near a zero, this zero does not vanish under small holomorphic changes. It moves, and it may split into several.
:::

Counting is one use of residues. The other one is to find areas. [Which definite integrals fall to residues?](/read/dev.ana.complex.residue-paths.beside-the-line)

## Problems

:::write exponential proof | Exactly $n$ solutions
Let $n \ge 1$ be a whole number, and let $c$ be a real number with $c > e$. Show that the equation $e^z = cz^n$ has exactly $n$ different solutions in the disc $|z| < 1$, and that one of them is real and positive.
+++ hint
How large is $|e^z|$ at most for $|z| = 1$? To see that the solutions are different, look at a zero of order at least $2$ of $cz^n - e^z$.
+++
For $|z| = 1$ we have $|e^z| \le e^{|z|} = e < c = |cz^n|$. So $cz^n - e^z$ has as many zeros in the disc as $cz^n$, that is $n$, counted with their orders. At a zero of order at least $2$ also the derivative is $0$, so $cz^n = e^z$ and $cnz^{n - 1} = e^z$. Then $z^n = nz^{n - 1}$. As $z = 0$ is no solution, $z = n$. But $|n| \ge 1$. So all orders are $1$, and there are $n$ different solutions.

The real function $cx^n - e^x$ is $-1$ at $0$ and $c - e > 0$ at $1$. So it has a zero between.
:::

:::write matrix proof | Eigenvalues near the diagonal
Let $A$ be a complex matrix with $n$ rows and columns and with the entries $a_{ij}$. For each row $i$ let $K_i$ be the closed disc around $a_{ii}$ whose radius is the sum of all $|a_{ij}|$ with $j \ne i$.

1. Show that each eigenvalue of $A$ lies in one of the discs.
2. Let $K_1$ have no point in common with the others. Show that exactly one eigenvalue lies in $K_1$, and that it is a zero of order $1$ of the characteristic polynomial.
3. Let moreover all entries of $A$ be real. Show that this eigenvalue is real.
4. What can you say without any calculation about the eigenvalues of $\begin{pmatrix}10 & 1 & 0\\1 & 5 & 1\\0 & 1 & 0\end{pmatrix}$?
+++ hint
For the first part take an eigenvector and look at its largest entry. For the second part make the entries beside the diagonal grow slowly from $0$ to their values, and count zeros of the characteristic polynomial.
+++
1. Let $Av = \lambda v$, and let $v_i$ be an entry of $v$ with the greatest absolute value. It is not $0$. Row $i$ says that $(\lambda - a_{ii})v_i$ is the sum of the $a_{ij}v_j$ with $j \ne i$. Divide by $v_i$. As $\bigl|\frac{v_j}{v_i}\bigr| \le 1$, the number $|\lambda - a_{ii}|$ is at most the radius of $K_i$.
2. For $0 \le t \le 1$ let $A_t$ have the same diagonal, and the entries $ta_{ij}$ beside it. Let $p_t$ be its characteristic polynomial. The discs of $A_t$ lie in those of $A$. Now $K_1$ and the other discs are closed and bounded, so there is a circle around $a_{11}$ a little larger than $K_1$ that meets none of the discs. By the first part $p_t$ has no zero on it. So the number of zeros of $p_t$ inside is an integral that depends continuously on $t$, and it is whole. Hence it does not change. For $t = 0$ the matrix is diagonal, and inside lies only $a_{11}$, once. So for $t = 1$ there is exactly one zero, of order $1$, and by the first part it lies in $K_1$.
3. For a real matrix with the eigenvalue $\lambda$ also $\bar\lambda$ is an eigenvalue. The centre of $K_1$ is real, so $\bar\lambda$ lies in $K_1$, too. There is only one, so $\bar\lambda = \lambda$.
4. The discs have the centres $10$, $5$, $0$ and the radii $1$, $2$, $1$. No two of them meet. So there are three real eigenvalues, one between $9$ and $11$, one between $3$ and $7$, one between $-1$ and $1$.
:::
