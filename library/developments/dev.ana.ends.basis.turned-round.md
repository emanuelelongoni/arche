---
id: dev.ana.ends.basis.turned-round
title: Is every shape a mixture of tones?
status: draft
commission: the reading "what-tones-make" of the inquiry "two-ends" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.ends.basis.turned-round/checks/
mathematics: dev.ana.ends.basis.turned-round/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

A rope hangs from the ceiling and is [tied to the floor][^rope]. Push it at some height with a small force, and note how far *this very place* gives way. Do the same at every height, always with the same force, and take the mean of all these numbers. In units in which the force is $1$ it is

$$\frac97 - \frac2{\ln8} \approx 0.3239 .$$

[^rope]: Its length is $1$, each piece has as much mass and weight as length, and at the floor it is pulled with $\frac17$. So the pull at the height $x$ is $p(x) = \frac17 + x$, and a shape $u$ under the load $f$ satisfies $-(pu')' = f$. [What does a push at one place do everywhere?](/read/dev.ana.ends.green.two-places)

You have only pushed. The rope has never swung, and you have not heard a tone. But the same rope also has [its tones][^tones] $\lambda_1 \approx 5.035$, $\lambda_2 \approx 20.519$, $\lambda_3 \approx 46.346$, and so on without end. Add their reciprocals, all of them, also those that nobody will ever calculate:

$$\frac1{\lambda_1} + \frac1{\lambda_2} + \frac1{\lambda_3} + \cdots = \frac97 - \frac2{\ln8} .$$

[^tones]: The tones are the numbers $\lambda = \omega^2$ for which the rope can swing as $u(x)\cos\omega t$, with a shape $u$ that is not $0$ everywhere. Then $-(pu')' = \lambda u$. [Which tones does an uneven string have?](/read/dev.ana.ends.tones.half-turns)

:::write guess line
How can pushes know the tones? What might a push at one place have to do with *all* tones at once?
:::

## Shares

A push at one place between the ends gives a shape with a kink. If this shape were a mixture of the shapes of the tones, the push would indeed know something about each of them. So let us ask for more: is *every* shape a mixture?

Let $u_1, u_2, u_3, \dots$ be the shapes of the tones. We take an interval $[a, b]$ with $a < b$, a positive pull $p$ with a continuous derivative, continuous springs $q$, [one condition at each end][^condition], and [the mass $w = 1$][^mass]. To each tone belongs one shape, up to a factor, and we choose a real one. The shapes of two different tones are perpendicular, $\int_a^bu_nu_m\,dx = 0$. Make each of them so large that $\int_a^bu_n^2\,dx = 1$.

[^condition]: At each end $\alpha u + \beta u' = 0$, with real numbers $\alpha$ and $\beta$ of its own that are not both $0$. So $u = 0$ is a held end, and $u' = 0$ a free one. [The exact words](/atom/ana.ends.problem)

[^mass]: Only to have shorter formulas. For a general continuous mass per length $w > 0$ the tones are given by $Lu = \lambda wu$. Then the integrals for lengths, right angles and shares get the factor $w$, and the sum of all $\frac1{\lambda_n}$ is $\int G(x, x)\,w(x)\,dx$. But the shape under a given load $f$ is $\int G(x, s)f(s)\,ds$, as here, without a factor.

:::pause
Suppose that $f = c_1u_1 + c_2u_2 + \cdots + c_Nu_N$. How can you find $c_3$ from $f$?
+++
Multiply by $u_3$ and integrate. All products but one have the integral $0$, and so $c_3 = \int_a^bfu_3\,dx$.
:::

So if $f$ is a mixture at all, we know its shares. For any measurable function $f$ for which $\int_a^b|f|^2dx$ is finite, let

$$c_n = \int_a^bf\,u_n\,dx .$$

The question is whether the shapes $c_nu_n$ together give $f$ back, or whether something is missing. In such integrals two functions that differ only on a set of size $0$ count as the same. So "not $0$" shall mean: not $0$ at almost every point. Something is missing for some $f$ exactly if there is a function, not $0$ in this sense, that is [perpendicular to all][^missing] $u_n$ and has no share in any tone.

[^missing]: Take from $f$ all its shares. What is left has no shares. That the sum of all $c_nu_n$ makes sense follows because $\sum|c_n|^2 \le \int|f|^2$ and because the space of these functions [has no gaps](/atom/ana.measure.lp).

For matrices we know the answer. [A symmetric matrix has a basis][^matrix] of perpendicular eigenvectors. To find the first one, look for the vector $x$ of length $1$ for which $\langle Ax, x\rangle$ has the greatest absolute value. So $A$ stretches it most, if one measures along $x$ itself. Then go on in the directions that are perpendicular to it.

[^matrix]: [Why does a symmetric matrix have perpendicular eigenvectors?](/read/dev.lin.spectral.symmetric.tilted-ellipse)

:::pause
Try the same here, for the even string: $Lu = -u''$ with $u(0) = u(1) = 0$. How much are the shapes $\sin n\pi x$ stretched? Where is the greatest stretch?
+++
$L\sin n\pi x = n^2\pi^2\sin n\pi x$. So the shapes are stretched by $\pi^2, 4\pi^2, 9\pi^2, \dots$ There is no greatest stretch, and the search does not even begin.
:::

## Turn it round

There is no greatest tone. But there is a lowest one, and there is one that is nearest to $0$. So do not look at $L$, but at what undoes it. There the tone nearest to $0$ gives the greatest stretch. We know what undoes $L$: [Green's function][^green]. If no shape can stand by itself, then for each continuous load $f$ the only shape with $Lu = f$ is

$$u(x) = \int_a^bG(x, s)\,f(s)\,ds .$$

[^green]: Here $Lu = -(pu')' + qu$. The number $G(x, s)$ tells how far the place $x$ gives way when one pushes at $s$. It is continuous, and $G(x, s) = G(s, x)$. If a shape can stand by itself, choose a real number $\kappa$ that is not a tone and take $q - \kappa$ instead of $q$. This lowers each tone by $\kappa$ and changes no shape.

We write $Tf$ for this function $u$. So $T$ takes a load and gives the shape under it, and $L$ takes the shape and gives the load. The integral makes sense for each load with a finite $\int|f|^2$, and we write $Tf$ there too. But then $L$ can no longer be applied at every point: under a load that jumps, the second derivative of the shape jumps.

:::pause
Let $u$ be the shape of the tone $\lambda$. What is $Tu$? And if $Tg = \mu g$ with a continuous $g \ne 0$ and a number $\mu \ne 0$, what do you know about $g$?
+++
$Lu = \lambda u$ says that $u$ is the shape under the load $\lambda u$. So $u = \lambda\,Tu$, and $Tu = \frac1\lambda u$. In the other direction, $\mu g$ is the shape under the load $g$. So $\mu Lg = g$, and $g$ is the shape of the tone $\frac1\mu$.
:::

So $T$ has the same shapes, and it stretches them by $\frac1{\lambda_1}, \frac1{\lambda_2}, \dots$, numbers that tend to $0$. This is what one should look for: an operator that nearly forgets almost everything. Each value of $Tf$ is an integral over all pushes, and that makes even a wild load into a continuous shape. In exact words, $T$ is [compact][^compact]. And as $G(x, s) = G(s, x)$, it is its own adjoint: $\int (Tf)\,\bar g\,dx = \int f\,\overline{Tg}\,dx$.

[^compact]: Out of the images $Tf_1, Tf_2, \dots$ of any functions with $\int|f_n|^2 \le 1$ one can choose a sequence that converges in the mean. This holds for [every operator with such a kernel](/atom/ana.hilbert.integral-operators).

For such operators the search for the greatest stretch works. It goes on as long as anything is left to stretch. We recall the result from [What remains when the dimension is infinite?](/read/dev.lin.spectral.infinite.one-entry-for-each-number)

:::atom ana.hilbert.spectral | The spectral theorem for compact operators
Let $T$ be compact and its own adjoint. Then there are perpendicular vectors $e_1, e_2, \dots$ of length $1$ and real numbers $\mu_n \ne 0$ with

$$Tf = \sum_n\mu_n\,\langle f, e_n\rangle\,e_n$$

for all $f$. If there are infinitely many, then $\mu_n$ tends to $0$.
:::

Here the $e_n$ are the shapes $u_n$ [up to factors][^cont], and $\mu_n = \frac1{\lambda_n}$. Look closely at what the theorem says and what it does not say. It gives back $Tf$, not $f$. A function with $Tf = 0$ has no share in any $u_n$. So all depends on one question: is there a load, not $0$, under which nothing moves?

[^cont]: If $Tg = \mu g$ and $\mu \ne 0$, then $g = \frac1\mu Tg$ is continuous after a change on a set of size $0$. So the pause applies to it.

It sounds impossible, and for a continuous load it is: $f = L(Tf) = 0$. But $f$ may be any measurable function with a finite integral of its square, and then $L$ cannot be applied. So let the smooth functions do the work.

*Proof that nothing is lost.* Let $Tg = 0$. Take any [smooth bump][^bump] $\varphi$ that is $0$ near both ends. It satisfies both conditions, so it is the shape under the load $L\varphi$, that is, $\varphi = T(L\varphi)$. Now move $T$ to the other side:

$$\begin{aligned} \int_a^bg\,\varphi\,dx &= \int_a^bg\cdot T(L\varphi)\,dx \\ &= \int_a^b(Tg)\cdot L\varphi\,dx = 0 . \end{aligned}$$

So $g$ is perpendicular to every bump. With bumps one comes as close as one likes to the function that is $1$ on an interval and $0$ elsewhere. So the integral of $g$ over every interval is $0$, and $g$ is $0$ at almost every point. $\blacksquare$

[^bump]: A real function with a continuous second derivative.

:::atom ana.ends.basis | Every shape is a mixture of tones
Let $f$ be a measurable function on $[a, b]$ with $\int_a^b|f|^2dx < \infty$, and let $c_n = \int_a^bfu_n\,dx$. Then

$$\int_a^b\Bigl|f - \sum_{n \le N}c_nu_n\Bigr|^2dx \to 0 \quad\text{for }N \to \infty .$$

If $f$ has a continuous second derivative and satisfies the conditions at both ends, then $f(x) = \sum_nc_nu_n(x)$ for every $x$, and the sums converge uniformly.
:::

These are [two different promises][^two]. The first one is for all these functions, but only in the mean. The second one is for every point, and it is given to functions that have a continuous second derivative and fit the ends. Others may be lucky. With two free ends the shares of the function $x$ give it back at every point, although its slope is not $0$ at the ends. But if the ends are held, a function must at least be $0$ there.

[^two]: ![two]
  The even string. Above, the shape $x(1 - x)$ and its first share alone, which one can hardly tell apart. Below, the function $1$ and the sum of its shares up to the ninth. At the ends the sum is always $0$.

:::pause
Why must the second promise fail for the function $f = 1$ on a string that is held at both ends?
+++
All shapes $u_n$ are $0$ at the ends. So each sum is $0$ there, and $f$ is $1$. In the mean this does no harm: the places where the sums are far from $1$ become smaller and smaller.
:::

Why is the second promise true? If $f$ has a continuous second derivative and fits, one can use $Lf$. [Its shares are $\lambda_nc_n$][^larger], and the sum of their squares is finite. So the $c_n$ themselves are much smaller, and this is enough for all points at once. ([All steps](/atom/ana.ends.basis.proof))

[^larger]: $\int u_n\,Lf = \int f\,Lu_n = \lambda_n\int fu_n$, by the formula of Lagrange. Here one needs that $f$ satisfies both conditions.

::drills shares

## The sum along the diagonal

Now to the pushes. We have found that $T$ stretches $u_n$ by $\frac1{\lambda_n}$, and that the $u_n$ are a basis. Think of a matrix once more. The sum of the eigenvalues of a matrix is the sum of the entries on its diagonal. Here the matrix is the function $G(x, s)$. Its diagonal is $G(x, x)$: how far does $x$ give way when one pushes at $x$?

:::pause
For fixed $x$, what is the share of the function $s \mapsto G(x, s)$ in the tone $u_n$? Write down the sum, set $s = x$, and integrate over $x$.
+++
The share is $\int_a^bG(x, s)\,u_n(s)\,ds = (Tu_n)(x) = \frac{u_n(x)}{\lambda_n}$. So one expects

$$G(x, s) = \sum_n\frac{u_n(x)\,u_n(s)}{\lambda_n} .$$

For $s = x$ this is $\sum\frac{u_n(x)^2}{\lambda_n}$. As $\int u_n^2 = 1$, the integral over $x$ is $\sum\frac1{\lambda_n}$.
:::

"One expects", because we know the sum over $s$ only in the mean, and the diagonal has no area. One must know that the sum converges at every single point, and that one may integrate it term by term. Both are true, and [the reason is a sign][^sign].

[^sign]: Take away the finitely many terms with $\lambda_n < 0$. What remains is a kernel that is never negative on the diagonal, else a small real load near such a place would give a negative sum of terms $\frac{c_n^2}{\lambda_n}$ with $\lambda_n > 0$. This holds after taking away further terms too. So the sums on the diagonal are bounded, and they grow. [The proof](/atom/ana.ends.trace.proof)

:::atom ana.ends.trace | The sum over all tones without knowing one
Let $0$ not be a tone. Then $G(x, s) = \sum_n\frac{u_n(x)\,u_n(s)}{\lambda_n}$ for all $x$ and $s$, and

$$\sum_n\frac1{\lambda_n} = \int_a^bG(x, x)\,dx .$$

:::

:::pause
For the even string of length $1$ with held ends $G(x, x) = x(1 - x)$ and $\lambda_n = n^2\pi^2$. What does the theorem say?
+++
$\frac1{\pi^2}\left(1 + \frac14 + \frac19 + \frac1{16} + \cdots\right) = \int_0^1x(1 - x)\,dx = \frac16$. So

$$1 + \frac14 + \frac19 + \frac1{16} + \cdots = \frac{\pi^2}6 .$$

:::

One of the most famous sums of all, by pushing a string. And the rope? There $G(x, x) = \frac{t\,(\ln8 - t)}{\ln8}$ with $t = \ln(1 + 7x)$, and [the area under it][^give] is $\frac97 - \frac2{\ln8}$.

[^give]: ![give]
  How far each place of the rope gives way to a push at this place. The area is about $0.3239$. The bar below has the same length, cut into $\frac1{\lambda_1}$, $\frac1{\lambda_2}$, $\frac1{\lambda_3}$, $\frac1{\lambda_4}$ and all the rest. The first tone alone has about six tenths of it.

:::recall guess
In the shape that a push at one place gives, the share of the $n$-th tone has the factor $\frac1{\lambda_n}$. (The other factor is $u_n$ at this place, and it may be $0$.) If one pushes and measures at the same place, the integral over all places makes the shapes of the tones disappear, and only the factors are left.
:::

This is not only pretty. All tones of the rope are positive, so $\frac1{\lambda_1}$ is less than the whole sum, and this is less than $0.3240$. So $\lambda_1 > 3.08$, by a calculation on a sheet of paper.

::drills diagonal

::live ana-ends/own-rope show=diagonal

## Can there be no tone at all?

Everything rested on $G(x, s) = G(s, x)$. Is this needed? Take the even string and put both conditions at the *same* end: $u(0) = 0$ and $u'(0) = 0$.

:::pause
Which tones has $-u'' = \lambda u$ with $u(0) = u'(0) = 0$? And is there an answer $u$ for each load $f$?
+++
There is no tone, for any number $\lambda$, not even a complex one. Value and slope at one point fix the solution, and here it is $0$. But for each continuous load there is exactly one answer, $u(x) = -\int_0^x(x - s)f(s)\,ds$.
:::

So this operator $T$ [is compact too][^volterra], and it has no eigenvector whatsoever. Its kernel is $-(x - s)$ for $s < x$, and $0$ for $s > x$. What happens at $s$ is felt at $x$ only on one side. It is not symmetric, and the spectral theorem does not speak about it. Look at its diagonal: there it is $0$. The integral over the diagonal is $0$, the sum over no tones at all.

[^volterra]: It has a kernel with a finite integral of its square. If $Tg = \mu g$ with $\mu \ne 0$, then $g$ is continuous after a change on a set of size $0$, and the pause applies. And $T$ is minus the double integral: $Tg = -J(Jg)$ with $(Jg)(x) = \int_0^xg\,ds$. So if $Tg = 0$, then $Jg = 0$ and $g = 0$ at almost every point, by taking the slope twice. Not even the eigenvalue $0$ is there.

Two conditions at one end give a motion that begins and goes on. Conditions at both ends give a thing that can sound.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If an operator stretches without bound, look at what undoes it. Its inverse may be nearly finite.
- Let there be one condition at each end, and let $0$ not be a tone. Then the inverse of the equation is an integral over pushes. It is compact and its own adjoint, so it has a basis of eigenvectors. These are the shapes of the tones. (If $0$ is a tone, shift all tones first.)
- To see that nothing is lost, test with smooth bumps, for which everything is allowed, and move the operator to the other side.
- In the mean every shape is a mixture of tones. At every point this is sure for shapes that are smooth and fit the ends.
- If $0$ is not a tone, the sum of the reciprocals of all tones is the integral over the diagonal. Nobody needs to know a tone for it.
:::

:::write proof proof | From memory
Let $Lu = -(pu')' + qu$ on $[a, b]$ with a condition at each end, as above, and let $0$ not be a tone. Let $G$ be Green's function, and let $(Tf)(x) = \int_a^bG(x, s)f(s)\,ds$. Let $g$ be *continuous*, and suppose that $\int_a^bg\,u\,dx = 0$ for the shape $u$ of every tone. Show that $g = 0$. You may use the spectral theorem for compact operators.
+++ hint
What does the theorem say about $Tg$? Then apply $L$.
+++
The operator $T$ is compact, because $G$ is continuous on a square, and it is its own adjoint, because $G$ is real and symmetric. By the spectral theorem $Tg = \sum\mu_n\langle g, e_n\rangle e_n$, where $Te_n = \mu_ne_n$ and $\mu_n \ne 0$. Each $e_n = \frac1{\mu_n}Te_n$ is continuous (after a change on a set of size $0$), so $e_n$ is the shape under the load $\frac1{\mu_n}e_n$, that is, $Le_n = \frac1{\mu_n}e_n$ with both conditions. So $e_n$ is the shape of a tone, and $\langle g, e_n\rangle$ is $0$ (for complex $e_n$ note that the conjugate is a shape of the same tone). So $Tg = 0$. As $g$ is continuous, $Tg$ is the shape under the load $g$, and $g = L(Tg) = 0$.
:::

## Problems

::problem x.ana.ends.squeeze

:::write fourth short | The next famous sum
Let $G$ be Green's function of the even string on $[0, 1]$ with held ends, $G(x, s) = x(1 - s)$ for $x \le s$. Show that $\displaystyle\int_0^1\!\!\int_0^1G(x, s)^2\,ds\,dx = \sum_n\frac1{\lambda_n^2}$, and find $1 + \frac1{2^4} + \frac1{3^4} + \cdots$
+++ hint
For fixed $x$ the shares of $s \mapsto G(x, s)$ are $\frac{u_n(x)}{\lambda_n}$. What is the integral of the square of a function in terms of its shares?
+++
For each function $f$ here $\int|f|^2 = \sum|c_n|^2$, since the $u_n$ are an orthonormal basis. So $\int_0^1G(x, s)^2ds = \sum\frac{u_n(x)^2}{\lambda_n^2}$. Integrate over $x$. All terms are at least $0$, so one may do it term by term, and the result is $\sum\frac1{\lambda_n^2} = \frac1{\pi^4}\sum\frac1{n^4}$. The double integral is twice the part with $x \le s$, by symmetry: $2\int_0^1(1 - s)^2\int_0^sx^2dx\,ds = \frac23\int_0^1s^3(1 - s)^2ds = \frac23\left(\frac14 - \frac25 + \frac16\right) = \frac1{90}$. So the sum is $\frac{\pi^4}{90}$.
:::
