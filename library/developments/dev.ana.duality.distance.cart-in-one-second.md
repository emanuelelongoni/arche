---
id: dev.ana.duality.distance.cart-in-one-second
title: How does one prove that nothing better exists?
status: draft
commission: the reading "how-prove-that-nothing-better" of the inquiry "banach" in docs/proposals/levels
checks: dev.ana.duality.distance.cart-in-one-second/checks/
mathematics: dev.ana.duality.distance.cart-in-one-second/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

A cart with the mass of one kilogram stands still on a rail without friction. In exactly one second it has to be one metre further on, and stand still again.

With a motor of $4$ newton it works. Drive forwards at full strength for half a second, and then backwards at full strength for half a second. The velocity rises to $2$ metres per second and falls to $0$ again, on average it is $1$, and so the cart has gone one metre.

:::write guess line
Can a cleverer driver do it with a weaker motor, say with $3.9$ newton? One may change the force at any moment and as often as one likes. If you think no: how would you convince somebody who has just tried a hundred plans and is sure that the next one will do?
:::

::live ana-banach/cart

## One line against all plans

Let $w(t)$ be the force at the time $t$, for $0 \le t \le 1$. As the mass is $1$, the velocity at the time $s$ is $v(s) = \int_0^sw(t)\,dt$. We allow every force that is bounded and has an integral. The motor must have the strength $M = \sup_t|w(t)|$. At the end the velocity has to be $0$, and the cart has to be $1$ metre further on:

$$\int_0^1 w(t)\,dt = 0, \qquad \int_0^1 (1 - t)\,w(t)\,dt = 1 .$$

[The second formula][^late] says that a force counts the more the earlier it acts.

[^late]: The way is $\int_0^1v(s)\,ds$, counted negative backwards. What the force adds to the velocity at the time $t$ stays for the rest of the time, $1 - t$. In a formula, one changes the order of the two integrals over $0 \le t \le s \le 1$, and gets $\int_0^1v(s)\,ds = \int_0^1(1 - t)\,w(t)\,dt$.

:::pause combine
Subtract half of the first equation from the second. What do you get, and what does it say about the strength $M$?
+++
$$1 = \int_0^1\Bigl(\frac12 - t\Bigr)w\,dt \le M \cdot \int_0^1\Bigl|\frac12 - t\Bigr|\,dt = \tfrac14M .$$
So $M \ge 4$.
:::

That is all. No plan was examined, and all plans are settled. The hundred failed attempts and the next one obey the same line: multiply by $\frac12 - t$, and integrate.

:::recall guess
This was your guess. If you wrote that one must look through all plans in a clever order, compare: one line is enough, if it is the right one.
:::

The line also tells how the best plan looks. If $|w| \le 4$ everywhere, then $4\,\bigl|\frac12 - t\bigr| - \bigl(\frac12 - t\bigr)w(t)$ is never negative, and for a plan that arrives its integral is $1 - 1 = 0$. So it is $0$ for almost all $t$: the force is $+4$ in the first half and $-4$ in the second, except perhaps on a set of times of the length $0$, which changes nothing in the motion. [Full strength forwards, then full strength backwards.][^bang]

[^bang]: Engineers call such a plan *bang-bang control*. It feels wrong to the passenger, but a ride with a continuous force needs a stronger motor, since such a force cannot jump from $4$ to $-4$. For example, $w(t) = 2\pi\sin 2\pi t$ gives the velocity $v(s) = 1 - \cos 2\pi s$. It is $0$ at the end and $1$ on average, so the cart arrives. The greatest force is $2\pi$ newton, a little more than $6.28$, at the time $\frac14$.

## The blind measurement

Where does the factor $\frac12 - t$ come from? Turn the task round. The demand that the cart stands still at the end allows us to add any multiple of the first equation, since it adds nothing. So for every number $c$

$$1 = \int_0^1(1 - t - c)\,w(t)\,dt \le M \cdot \int_0^1|1 - t - c|\,dt .$$

The best line is the one with the smallest integral on the right. [This is a problem of a nearest point][^near]: how close does a constant $c$ come to the function $1 - t$, if one measures by the area between them? The answer is $c = \frac12$, and the distance is $\frac14$.

[^near]: ![near]
  The function $1 - t$ and the constant $\frac12$. The area between them is $\frac14$. For a constant $c$ from $0$ to $1$ the two triangles have the area $\frac12\bigl(c^2 + (1 - c)^2\bigr) = \frac14 + \bigl(c - \frac12\bigr)^2$, and for every other $c$ the area is $\bigl|c - \frac12\bigr| \ge \frac12$. So only $c = \frac12$ gives $\frac14$.

And now look at the best plan from the side of this second problem. Let $w$ be this plan, $4$ in the first half and $-4$ in the second. Divide it by its strength $4$, and use it as a measurement of functions: $f(g) = \int_0^1g(t)\,\tfrac14w(t)\,dt$. It never shows more than the area under $|g|$, it shows $0$ for all constants, and it shows $\frac14$ for $1 - t$. A measurement of this kind proves that *no* constant comes nearer than $\frac14$:

$$\tfrac14 = f(1 - t) = f(1 - t - c) \le \int_0^1|1 - t - c|\,dt .$$

So here are two problems, and the solution of each is a proof for the other. *The best plan proves that the constant is best, and the best constant proves that the plan is best.*

::drills blind

## It always works

From here on all spaces, functions and sequences are real. Let $X$ be a normed space and $U$ a subspace: the things that one may use freely. How far is $x$ from $U$? [The distance][^free] is
$$d = \inf_{u \in U}\|x - u\| .$$

[^free]: It is the length of $x$ if the vectors of $U$ and all their limits count as zero. For $d = 0$ says that $x$ is a limit of vectors of $U$, and $x$ need not lie in $U$. [What is the length of a vector if a subspace counts as zero?](/read/dev.ana.operators.quotient.free-rides)

Every $u$ in $U$ gives an upper bound for $d$. A lower bound comes from any linear $f$ with $\|f\| \le 1$ that is *blind* to $U$, that is, $f(u) = 0$ for all $u$ in $U$. For then $f(x) = f(x - u) \le \|x - u\|$ for every $u$. Is there always a blind measurement that shows the full distance?

:::write extend proof | Build it
Let $d > 0$. Define $g$ on the vectors $u + tx$ by $g(u + tx) = td$.

1. Why has $g$ no other choice?
2. Show that $|g(y)| \le \|y\|$ for all these vectors.
3. What gives you the measurement on the whole space?
+++ hint
For the second part take the factor $t$ out of $\|u + tx\|$. What remains is the distance of $x$ from some vector of $U$.
+++
1. It is to be $0$ on $U$ and $d$ at $x$, and linear. And there is such a $g$: as $d > 0$, $x$ is not in $U$. If $u + tx = u' + t'x$, then $(t - t')x$ is in $U$, so $t = t'$ and $u = u'$. So each of our vectors has only one $t$, and $td$ depends on it in a linear way.

2. For $t = 0$ the value is $0$. For $t \ne 0$
$$\|u + tx\| = |t|\,\Bigl\|x - \Bigl(-\frac ut\Bigr)\Bigr\| \ge |t|\,d = |g(u + tx)| ,$$
since $-\frac ut$ lies in $U$, and no vector of $U$ is nearer to $x$ than $d$.

3. The [theorem of Hahn and Banach](/read/dev.ana.measure.hahn-banach.price-of-a-pear). It extends $g$ to a linear $f$ on $X$ with $|f(y)| \le \|y\|$ for all $y$.
:::

If $d = 0$, the measurement $f = 0$ shows the full distance.

:::atom ana.duality.distance | The distance is a largest measurement
Let $X$ be a real normed space, $U$ a subspace, $x \in X$ and $d = \inf_{u \in U}\|x - u\|$. Then
$$d = \max\{f(x) : f \in X^*,\ \|f\| \le 1,\ f = 0 \text{ on } U\} .$$
So $x$ lies in the closure of $U$ if and only if $f(x) = 0$ for all $f \in X^*$ with $f = 0$ on $U$.
:::

Here $X^*$ is the space of the bounded linear functions on $X$. Look at the two words. On the left stands an infimum, and perhaps no $u$ is nearest. On the right stands a *maximum*: the proof that nothing is nearer [always exists][^sides].

[^sides]: One calls such a pair of problems *dual* to each other. One of them looks for the smallest cost, the other for the best lower bound.

With an angle, one knows such a proof from the plane: [the error of the shadow is perpendicular][^shadow] to the subspace. The blind measurement takes over the task of the right angle in spaces that have no angles.

[^shadow]: If the error is not $0$, take $f(y) = \langle y, n\rangle$, where $n$ is the unit vector in the direction of the error. If it is $0$, take $f = 0$. [How is the shadow of a vector computed?](/read/dev.lin.nearest.shadow.stick-and-table)

::drills distance

## Can everything be reached?

The second sentence of the theorem is used even more often than the first. Somebody gives you a collection of functions, and asks whether their combinations come near to *every* function. It looks as if one had to construct approximations. Instead, ask: *which measurement is blind to all of them?* If only $0$ is, the combinations come near to everything.

:::pause odd
Take the functions $1, x^2, x^4, x^6, \dots$ on the interval from $-1$ to $1$, with $\max|h|$ as length. Find a measurement different from $0$ that is blind to all of them. What does it say?
+++
For example $f(h) = h(1) - h(-1)$. It is $0$ for every even power, and not $0$ for $h(x) = x$. As $|f(h)| \le 2\max|h|$, the function $\frac12f$ is honest, and it shows $1$ for $x$. So no combination of even powers comes nearer to $x$ than $1$. The constant $0$ is as good as any.
:::

:::write shift proof | A row of numbers that reaches everything
Let $a$ be a number with $0 < |a| < 1$. In the space $\ell^2$ of the sequences with a finite sum of squares take the vectors $v_k = (1, a^k, a^{2k}, a^{3k}, \dots)$ for $k = 1, 2, 3, \dots$ Show that their combinations come near to every vector of $\ell^2$. You may use that every bounded linear function on $\ell^2$ is of the form $f(x) = \sum_{n \ge 0}b_nx_n$ with $b$ in $\ell^2$, and that a power series that is $0$ at points different from $0$ that tend to $0$ has only zeros as coefficients.
+++ hint
Suppose that $f$ is blind to all $v_k$. Which power series has zeros at $a, a^2, a^3, \dots$?
+++
Let $f$ be blind to all $v_k$. Then $\sum_nb_n(a^k)^n = 0$ for every $k$. The power series $B(z) = \sum b_nz^n$ converges for $|z| < 1$, because the $b_n$ are bounded. It is $0$ at the points $a, a^2, a^3, \dots$, which tend to $0$ and are not $0$. So all $b_n = 0$, that is, $f = 0$. By the theorem every vector lies in the closure of the span.

Try to do this by hand, by a combination of the $v_k$ that comes near to $(0, 1, 0, 0, \dots)$, and you will see what has been saved.
:::

::drills dense

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To prove that nothing is better, do not look at the attempts. Look for one linear measurement of norm at most $1$ that is blind to everything free and shows much at the target.
- The best measurement of this kind shows exactly the distance, and it always exists.
- A subspace comes near to every vector if and only if only the zero measurement is blind to it.
- A vector $u$ of the subspace gives an upper bound for the distance, a blind measurement of norm at most $1$ a lower one. If the two numbers are equal, each proves that the other is best. The best measurement always exists, a nearest vector need not.
:::

## Problems

:::write start proof | Without stopping
The cart may now arrive with any velocity. Only the way counts: $\int_0^1(1 - t)w(t)\,dt = 1$. How strong must the motor be, and what is the best plan? And how strong must it be if the cart has two seconds for its metre, and stands still at the beginning and at the end?
+++ hint
In the second part let the time run from $0$ to $2$. Which factor takes the place of $\frac12 - t$?
+++
Let $M = \sup|w|$. Without the condition on the velocity there is nothing to subtract: $1 \le M\int_0^1(1 - t)\,dt = \frac12M$. So $2$ newton are needed, and they are enough, if one pushes forwards all the time.

With two seconds the way is $\int_0^2(2 - t)w\,dt = 1$ and the velocity at the end $\int_0^2w\,dt = 0$. So $1 = \int_0^2(1 - t)w\,dt \le M\int_0^2|1 - t|\,dt = M$. One newton is enough: push for one second forwards and for one second backwards. In the same way, for a ride of $T$ seconds from rest to rest one gets $1 = \int_0^T(\frac T2 - t)w\,dt \le \frac{T^2}4M$, and the full push forwards and then backwards, $\frac T2$ seconds each, reaches the bound. So twice the time needs only a quarter of the force.
:::

:::write moments proof | A function without moments
Let $h$ be a continuous function on $[0, 1]$ with $\int_0^1h(x)\,x^n\,dx = 0$ for $n = 0, 1, 2, \dots$ Use the theorem of Weierstrass, that every continuous function is a uniform limit of polynomials, to show that $h = 0$. How does this fit the theorem on blind measurements?
+++ hint
Which measurement is blind to all polynomials here? Apply it to $h$ itself.
+++
The measurement $f(g) = \int_0^1h(x)g(x)\,dx$ satisfies $|f(g)| \le \int|h| \cdot \max|g|$, so it is bounded for the length $\max|g|$. It is blind to all powers, and so to all polynomials. These come near to every continuous function. So $f$ is $0$ on all of them, in particular $f(h) = \int_0^1h^2 = 0$. As $h$ is continuous, $h = 0$.

This is the easy direction of the theorem: if a subspace comes near to everything, only $0$ is blind to it. The other direction would turn the argument round. Suppose that one could show without Weierstrass's theorem that *every* bounded measurement that is blind to all powers is $0$. Then his theorem would follow. Our calculation does not show this. It treats only the measurements that come from a continuous $h$, and it uses his theorem. The value at $0$, for example, does not come from such an $h$. For if $g(0) = \int_0^1hg\,dx$ for all continuous $g$, take $g(x) = (1 - x)^n$. Then $1 \le \frac{\max|h|}{n + 1}$ for every $n$, and this is false for large $n$.
:::

:::write gap proof | A sequence that keeps its distance
On the space of all bounded sequences, with $\sup|x_n|$ as length, let $U$ be the set of all sequences of the form $(y_1 - y_2,\ y_2 - y_3,\ y_3 - y_4,\ \dots)$ with $y$ bounded. Show that the distance of $(1, 1, 1, \dots)$ from $U$ is $1$. What does the theorem then promise?
+++ hint
Suppose that all $|1 - (y_n - y_{n+1})| \le q < 1$. Add up many of the differences.
+++
$U$ is a subspace, and $0$ has the distance $1$ from the sequence of ones. Suppose that some $y$ gives a distance $q < 1$. Then $y_n - y_{n+1} \ge 1 - q$ for all $n$, so $y_1 - y_{N+1} \ge N(1 - q)$ for every $N$. This is not bounded, although $y$ is. So the distance is $1$.

The theorem promises a measurement $f$ of all bounded sequences with $\|f\| \le 1$, with $f(1, 1, 1, \dots) = 1$, and with $f(y_1, y_2, \dots) = f(y_2, y_3, \dots)$ for every bounded $y$. It does not care when one begins to count.
:::

This last measurement deserves a closer look. [Can every bounded sequence have a limit?](/read/dev.ana.duality.banach-limit.never-settles)
