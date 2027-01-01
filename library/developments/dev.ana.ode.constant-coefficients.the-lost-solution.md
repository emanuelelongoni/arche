---
id: dev.ana.ode.constant-coefficients.the-lost-solution
title: What does an equation with many derivatives ask?
status: draft
commission: the reading "what-equation-many-derivatives-ask" of the inquiry "exponential" in docs/proposals/levels (issue 1651)
checks: dev.ana.ode.constant-coefficients.the-lost-solution/checks/
mathematics: dev.ana.ode.constant-coefficients.the-lost-solution/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A heavy door has a closer: a spring that pulls it shut, and oil that brakes it. With little oil the door swings through several times. With much oil it creeps, and one stands in the draught. [Somewhere between them is the best setting][^doors].

In suitable units the angle $y$ of the door obeys

$$y'' + 2cy' + y = 0 ,$$

where $c > 0$ says how much the oil brakes. Try $y = e^{\lambda t}$. Then $\lambda^2 + 2c\lambda + 1 = 0$, so $\lambda = -c \pm \sqrt{c^2 - 1}$. Two roots give two solutions, and with them one can fit every beginning: a place and a speed.

But for $c = 1$ both roots are $-1$. One solution is lost, just there where the door is at its best. Where is it?

[^doors]: ![doors]
  The angle of the door for $c = \frac15$, $c = 1$ (the strong line) and $c = 3$. In each case it is let go at rest.

:::write guess line | Write your guess
For $c = 1$ one solution is $e^{-t}$. There must be another one, that is not a multiple of it. What could it look like?
:::

## The derivative as an operator

Let $D$ be the operator that takes a function to its derivative. Then the law of the door is $(D^2 + 2cD + 1)y = 0$: *which functions does this polynomial in $D$ turn into zero?* This is [the question about one equation for an operator](/read/dev.lin.annihilate.equation.one-more-than-itself), and one can factor. For $c = 1$ it is

$$(D + 1)^2y = 0 .$$

What does $D - \lambda$ do with a function? Every function can be written as $e^{\lambda t}u$ with another function $u$.

:::pause
Calculate $(D - \lambda)(e^{\lambda t}u)$. Which functions does $(D - \lambda)^m$ turn into $0$?
+++
By the product rule

$$\begin{aligned} (D - \lambda)(e^{\lambda t}u) &= \lambda e^{\lambda t}u + e^{\lambda t}u' - \lambda e^{\lambda t}u \\ &= e^{\lambda t}u' . \end{aligned}$$

So *$D - \lambda$ does to $e^{\lambda t}u$ what $D$ does to $u$*. If one does this $m$ times, the result is $e^{\lambda t}u^{(m)}$. It is $0$ exactly if $u^{(m)} = 0$, that is, if $u$ is a polynomial of degree less than $m$.
:::

:::recall guess
For $c = 1$ the solutions are $(\alpha + \beta t)e^{-t}$. The lost solution is $te^{-t}$:
:::

So the factor $t$ comes from the constant functions, which $D$ turns into $0$, and from the function $t$, which $D^2$ turns into $0$. It is [the ball on the ice](/read/dev.ana.ode.exponential.ball-on-the-ice) again.

If a polynomial has several roots, [the kernel falls apart into the kernels for the single roots][^split]. This is all that is needed. And the same works for sequences, where the shift takes the place of the derivative.

[^split]: This was proved for all operators and coprime polynomials, also in infinite dimension: [How do the factors of a polynomial split a space?](/read/dev.lin.canonical.primary.four-derivatives)

:::atom ana.ode.constant-coefficients | Differential equations and recurrences
Let $p(X) = (X - \lambda_1)^{m_1}\cdots(X - \lambda_r)^{m_r}$ with different complex numbers $\lambda_i$ and $m_i \ge 1$.

(a) Let $D$ be the derivative on the space of the functions $\mathbb{R} \to \mathbb{C}$ that can be differentiated as often as one likes. The solutions of $p(D)y = 0$ have the basis $t^ke^{\lambda_it}$ with $1 \le i \le r$ and $0 \le k < m_i$.

(b) Let $S$ be the shift $(Sa)_j = a_{j + 1}$ on the space of the complex sequences $a_0, a_1, \dots$ If all $\lambda_i \ne 0$, the solutions of $p(S)a = 0$ have the basis $\binom jk\lambda_i^j$ with the same $i$ and $k$.

(c) If $\lambda_i = 0$ for one $i$, the sequences for this $i$ are replaced by the $m_i$ sequences that are $1$ at one place $j < m_i$ and $0$ elsewhere.
:::

:::pause
Prove (b) for one root $\lambda \ne 0$ in the same way: write $a_j = \lambda^ju_j$. What is $((S - \lambda)a)_j$ in terms of $u$?
+++
$((S - \lambda)a)_j = \lambda^{j + 1}u_{j + 1} - \lambda^{j + 1}u_j = \lambda^{j + 1}(u_{j + 1} - u_j)$. So $S - \lambda$ takes the differences of $u$, up to a factor that is not $0$. For $k \ge 1$ the sequence $\binom jk$ has the differences $\binom j{k - 1}$, and for $k = 0$ it is constant and has the differences $0$. So after $m > k$ steps it is $0$. And $u$ is determined by $u_0, \dots, u_{m - 1}$ and the condition that the $m$-th differences vanish. The $\binom jk$ with $k < m$ give every such beginning exactly once.
:::

For example $a_{j + 2} = 4a_{j + 1} - 4a_j$ belongs to $X^2 - 4X + 4 = (X - 2)^2$. So $a_j = (\alpha + \beta j)2^j$.

::drills roots

## The best door

Now we can say which setting is best. In the long run the slower of the two solutions counts.

:::pause
How fast do the solutions die out for $c < 1$, for $c = 1$ and for $c > 1$? For which $c$ is the slowest solution as fast as possible?
+++
For $c < 1$ the roots are $-c \pm i\sqrt{1 - c^2}$, and every real solution other than $0$ swings to and fro between $Ce^{-ct}$ and $-Ce^{-ct}$, with a constant $C > 0$. For $c > 1$ both roots are real, and the slower one is $-c + \sqrt{c^2 - 1} = \frac{-1}{c + \sqrt{c^2 - 1}}$, which lies between $-1$ and $0$. So for every $c \ne 1$ some solution dies out only like $e^{-rt}$ with an $r < 1$. For $c = 1$ and $t \ge 0$ all solutions are at most a constant times $(1 + t)e^{-t}$, and this is smaller in the long run than $e^{-rt}$ for every $r < 1$. *So $c = 1$ is best.*
:::

The solution with $y(0) = 1$ and $y'(0) = 0$ is then $(1 + t)e^{-t}$. It stays positive for all $t \ge 0$. The door closes without swinging through.

::live ana-ode/door

Does the lost solution come out of nothing? No. For two different roots $\lambda, \mu$ the function

$$\frac{e^{\mu t} - e^{\lambda t}}{\mu - \lambda}$$

is a solution. Now let $\mu$ come near to $\lambda$. This is the slope of $e^{\lambda t}$, *if one moves $\lambda$ and not $t$*. It tends to $te^{\lambda t}$. So the second solution was there all the time, hidden in the difference of the two.

## Somebody pushes

What if the door does not move by itself? Somebody leans on it, or the wind comes. Then

$$y'' + 2cy' + y = g(t)$$

with a given continuous function $g$. In the language of the laws with many numbers this is $x' = Ax + G(t)$ with $x = (y, y')$ and $G(t) = (0, g(t))$: only the speed is pushed.

Without a push $e^{-tA}x(t)$ [does not change][^undo]. So watch this vector now.

[^undo]: That is how we saw that there is only one solution: seen from the carousel a rider does not move. [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

:::pause
Let $x' = Ax + G$ with any continuous $G$, and $w(t) = e^{-tA}x(t)$. What is the slope of $w$? Go back to $x$.
+++
$w' = -e^{-tA}Ax + e^{-tA}(Ax + G) = e^{-tA}G$. So $w(t) = x(0) + \int_0^te^{-sA}G(s)\,ds$. Apply $e^{tA}$.
:::

:::atom ana.ode.variation | The answer to a push
Let $A$ be a complex $n$ by $n$ matrix, $J$ an interval, $t_0$ in $J$, and $g \colon J \to \mathbb{C}^n$ continuous. The only solution of $x' = Ax + g(t)$ on $J$ with $x(t_0) = x_0$ is

$$x(t) = e^{(t - t_0)A}x_0 + \int_{t_0}^te^{(t - s)A}g(s)\,ds .$$
:::

Read the integral slowly. At every past moment $s$ there was a small push $g(s)\,ds$. Since then the time $t - s$ has gone by, and the push has moved on by itself, by $e^{(t - s)A}$. *For $t \ge t_0$ the state is what has become of the beginning, plus what has become of all pushes since then.*

For $y'' + y = g$ with $y(0) = y'(0) = 0$ a push of the size one at the time $s$ becomes $\sin(t - s)$ at the time $t$. So

$$y(t) = \int_0^t\sin(t - s)\,g(s)\,ds .$$

## A push in its own time

Take a swing without friction, $y'' + y = g$, and push it in its own rhythm, $g = \cos t$. The integral gives

$$y(t) = \frac t2\sin t .$$

The swing goes higher and higher, without end. There is again a factor $t$. Is it the same $t$ as that of the door?

:::pause
Which polynomial in $D$ turns the push $\cos t$ into $0$? So which one turns $y$ into $0$?
+++
$(D^2 + 1)\cos t = 0$. So $(D^2 + 1)^2y = (D^2 + 1)\cos t = 0$. The polynomial $(X^2 + 1)^2$ has the roots $i$ and $-i$, *each of them twice*. That is where the factor $t$ comes from.
:::

If the push has another rhythm, $g = \cos\omega t$ with $\omega > 0$ and $\omega \ne 1$, then $y$ is killed by $(D^2 + \omega^2)(D^2 + 1)$. All four roots are different. So no factor $t$ occurs, and the swing stays bounded. *In resonance a root of the swing and a root of the push are the same, so it counts twice.* In general, if some polynomial in $D$ other than $0$ kills the push, take one of the smallest degree. For a common root the two multiplicities $a$ and $b$ are added, and the power $t^{a + b - 1}$ [really occurs][^power]. (Not every push is killed by such a polynomial: [$e^{t^2}$ is not][^square].)

[^power]: Let $\lambda$ be the common root, $a$ times a root of the equation and $b$ times one of the push. The part of $y$ that belongs to $\lambda$ is $e^{\lambda t}u$ with a polynomial $u$. A factor $D - \mu$ with $\mu \ne \lambda$ does not change the degree of $u$, and $(D - \lambda)^a$ lowers it by $a$, or gives $0$. What comes out is the part of the push that belongs to $\lambda$. Its polynomial has the degree $b - 1$, for otherwise fewer factors would kill the push. So $u$ has the degree $a + b - 1$.

[^square]: Its $n$-th derivative is $P_ne^{t^2}$ with $P_0 = 1$ and $P_{n + 1} = P_n' + 2tP_n$. So $P_n$ has the degree $n$. A combination of finitely many of them in which not all coefficients are $0$ has a term of highest degree, so it is not $0$.

::drills pushes

::live ana-ode/rhythm

:::write whole-proof proof | All that is killed
Let $\lambda$ be a complex number and $m \ge 1$. Prove without looking back that the functions $y \colon \mathbb{R} \to \mathbb{C}$ that can be differentiated as often as one likes and satisfy $(D - \lambda)^my = 0$ are exactly the functions $e^{\lambda t}u(t)$ with a polynomial $u$ of degree less than $m$.
+++ hint
Put $u = e^{-\lambda t}y$.
+++
For any such $y$ let $u = e^{-\lambda t}y$. So $y = e^{\lambda t}u$. By the product rule $(D - \lambda)(e^{\lambda t}u) = e^{\lambda t}u'$. Using this $m$ times we get $(D - \lambda)^my = e^{\lambda t}u^{(m)}$. As $e^{\lambda t}$ is never $0$, this is $0$ exactly if $u^{(m)} = 0$. A function whose derivative is $0$ is constant. So $u^{(m - 1)}$ is constant. For $m = 1$ this is $u$ itself. For $m \ge 2$ it follows that $u^{(m - 2)}$ is a polynomial of degree at most $1$, and so on. After $m$ steps $u$ is a polynomial of degree less than $m$. Conversely the $m$-th derivative of such a polynomial is $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A linear equation with constant coefficients and without a push asks which functions a polynomial in $D$ turns into $0$.
- $D - \lambda$ does to $e^{\lambda t}u$ what $D$ does to $u$. So a root that occurs $m$ times gives $e^{\lambda t}, te^{\lambda t}, \dots, t^{m - 1}e^{\lambda t}$.
- For sequences the shift takes the place of $D$, and $\binom jk\lambda^j$ that of $\frac{t^k}{k!}e^{\lambda t}$, if $\lambda \ne 0$.
- With a push the state is what has become of the beginning, plus what has become of all pushes since then.
- If the push is killed by some polynomial in $D$ other than $0$, take one of the smallest degree. If it has a root in common with the polynomial of the equation, the multiplicities are added, and a higher power of $t$ appears.
:::

## Problems

:::write coming-together proof | Two roots come together
For $c \ge 1$ let $y_c$ be the solution of $y'' + 2cy' + y = 0$ with $y(0) = 0$ and $y'(0) = 1$. The door is shut and gets a push.

(a) Find $y_c$ for $c > 1$. Write it with $\omega = \sqrt{c^2 - 1}$.

(b) Find $y_1$, and show that $y_c(t) \to y_1(t)$ for every $t$ if $c \to 1$ from above.

(c) At what time does the door with $c = 1$ stand open widest, and how wide?
+++ hint
(a) The roots are $-c + \omega$ and $-c - \omega$. (b) What is $\frac{e^{\omega t} - e^{-\omega t}}{2\omega}$ for small $\omega$?
+++
(a) A sum $\alpha e^{(-c + \omega)t} + \beta e^{(-c - \omega)t}$ is $0$ at $t = 0$ if $\beta = -\alpha$. The slope there is $2\alpha\omega$, so $\alpha = \frac1{2\omega}$, and

$$y_c(t) = e^{-ct}\,\frac{e^{\omega t} - e^{-\omega t}}{2\omega} .$$

(b) $y_1 = te^{-t}$, for this is a solution with the right place and speed at $0$. The fraction in (a) is the mean slope of $e^{st}$ as a function of $s$ between $-\omega$ and $\omega$. For $\omega \to 0$ it tends to the slope at $s = 0$, which is $t$. And $e^{-ct} \to e^{-t}$.

(c) $y_1' = (1 - t)e^{-t}$ is $0$ only for $t = 1$, positive before and negative after. So the door is open widest at $t = 1$, with the angle $\frac1e$. *A formula with $\sqrt{c^2 - 1}$ in the denominator looks as if something terrible happened at $c = 1$. Nothing happens. Only the formula breaks, and not the door.*
:::

:::write sums proof | Sums of squares without a trick
Let $a_n = 0^2 + 1^2 + 2^2 + \cdots + n^2$ for $n \ge 0$.

(a) Show that $(S - 1)a$ is the sequence $(n + 1)^2$, and that $(S - 1)^4a = 0$.

(b) Conclude that $a_n$ is a combination of $\binom n0, \binom n1, \binom n2, \binom n3$, and find it from the values $0, 1, 5, 14$.

(c) Let $f$ be any polynomial of degree $d \ge 0$ with complex coefficients. Show that $f(0) + f(1) + \cdots + f(n)$ is a polynomial in $n$ of degree $d + 1$.
+++ hint
The operator $S - 1$ takes differences. What does it do to the degree of a polynomial?
+++
(a) $a_{n + 1} - a_n = (n + 1)^2$. The difference $f(n + 1) - f(n)$ of a polynomial of degree $d \ge 1$ has the degree $d - 1$, and that of a constant is $0$. So three more differences turn $(n + 1)^2$ into $0$.

(b) By the theorem with $\lambda = 1$ and $m = 4$ the $\binom nk$ with $k < 4$ are a basis of the solutions. For $n = 0$: the coefficient of $\binom n0$ is $0$. For $n = 1$: that of $\binom n1$ is $1$. For $n = 2$: $5 = 2 + 1 \cdot 3$, so the next one is $3$. For $n = 3$: $14 = 3 + 3 \cdot 3 + 2$, so the last one is $2$. So

$$\begin{aligned} a_n &= \binom n1 + 3\binom n2 + 2\binom n3 \\ &= \frac{n(n + 1)(2n + 1)}6 . \end{aligned}$$

(c) Let $b_n$ be the sum. Then $(S - 1)b$ is the polynomial $f(n + 1)$ of degree $d$. So $d + 1$ more differences give $0$, and $(S - 1)^{d + 2}b = 0$. So $b_n$ is a combination of the $\binom nk$ with $k \le d + 1$, a polynomial of degree at most $d + 1$. If its degree were smaller, the difference $f(n + 1)$ would have a degree smaller than $d$, or be $0$. *A sum is an equation for the shift, as an integral is one for the derivative.*
:::
