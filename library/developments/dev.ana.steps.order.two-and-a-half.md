---
id: dev.ana.steps.order.two-and-a-half
title: Do many small errors stay small?
status: draft
commission: the reading "do-small-errors-stay-small" of the inquiry "small-steps" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.ana.steps.order.two-and-a-half/checks/
mathematics: dev.ana.steps.order.two-and-a-half/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Money grows at the rate of one hundred percent a year, and it grows all the time. If you add the interest only once, at the end of the year, one euro becomes $2$. If you add it twice, you get $1.5 \cdot 1.5 = 2.25$. With ten times it is $1.1^{10} \approx 2.594$. The true value is $e \approx 2.71828$.

So one takes small steps, and more of them. Yet with ten times it is still wrong by more than a tenth, and [after the first step each one starts from a value that is wrong already][^fan].

[^fan]: ![fan]
  The straight pieces follow the direction at their beginning. Each corner lies on another true curve, and the curves run apart.

:::write guess line
With twice as many steps, what do you expect to happen to the error? And what if one takes a million times as many?
:::

## Follow the direction for a while

The law of growth is $y' = y$. More generally, a law $y' = f(y)$ says for each value in which direction things go on. *Euler's method* takes this direction, follows it for a short time $h$, and asks again:

$$z_{k+1} = z_k + h\,f(z_k) .$$

Let us count errors for $y' = y$ from $1$, at the time $1$. The third column belongs to a second method, which we shall find in a moment.

| steps | Euler | the other one |
|---|---|---|
| $10$ | $0.125$ | $0.0042$ |
| $20$ | $0.065$ | $0.0011$ |
| $40$ | $0.033$ | $0.00028$ |
| $80$ | $0.017$ | $0.00007$ |

:::pause
What does it bring to double the number of steps?
+++
It halves the error of Euler's method, nearly. It divides that of the other method by about $4$.
:::

The first column promises little. For each further digit one has to work ten times as hard.

## One step, and then all of them

What is wrong with a single step, if it begins on the true curve? The curve bends away from its direction. By Taylor's formula it is [away by at most][^taylor] $\frac M2h^2$ after the time $h$, where $M$ is a bound for $|y''|$.

[^taylor]: This is the remainder $\frac{h^2}{2}y''(s)$ at some point $s$ in between. It holds for one unknown function. For several the bound is the same.

There are $\frac Th$ steps up to the time $T$. If the errors simply added up, the sum would be at most

$$\frac Th \cdot \frac M2h^2 = \frac{TM}{2}\,h .$$

One power of $h$ is used up by the number of steps. What remains goes to zero with $h$, as the table shows.

But they do not simply add up. A wrong value $z$ can give a wrong direction $f(z)$, and then an old error can grow. By how much? Suppose that $|f(x) - f(w)| \le L|x - w|$ for all $x$ and $w$. Then a step turns the distance $|x - w|$ into

$$\begin{gathered} |x + hf(x) - w - hf(w)| \\ \le (1 + hL)\,|x - w| . \end{gathered}$$

After $\frac Th$ steps the factor has become $(1 + hL)^{T/h}$. This is [at most $e^{LT}$][^exp], however small the steps are.

[^exp]: Since $1 + x \le e^x$. The same bound belongs to the true motions: two of them move apart by the factor $e^{LT}$ at most, as in [Does the present fix the future?](/read/dev.ana.contract.picard.one-future)

So early errors are enlarged, but only by a factor that does not know $h$. That is the whole secret. It works for each method whose single step enlarges distances by such a factor at most.

:::atom ana.steps.one-step | From one step to the whole way
Let a method go in steps of length $h$ up to the time $T$, and suppose:

- one step turns two values at the distance $d$ into values at a distance of at most $(1 + hL)\,d$, with $L > 0$,
- a step that begins on the true curve $y$ misses it by at most $Ch^{p+1}$.

If the calculation begins on the curve, its error up to the time $T$ is at most

$$C\,\frac{e^{LT} - 1}{L}\,h^p .$$
:::

If the second condition holds with one $C$ for all $h$, one says that the method has the *order* $p$ for this curve. Euler's method has the order $1$.

:::pause
Let $E_k$ be the error after $k$ steps. Which inequality leads from $E_k$ to $E_{k+1}$? And what does $E_0 = 0$ give for $E_3$?
+++
$E_{k+1} \le (1 + hL)E_k + Ch^{p+1}$: the old error is enlarged, and a new one is added. With $q = 1 + hL$ we get $E_3 \le Ch^{p+1}(1 + q + q^2)$.
:::

From here it is a geometric series: $1 + q + \cdots + q^{k-1} = \frac{q^k - 1}{hL}$. The $h$ below the line takes away one power, and $q^k \le e^{LT}$.

::drills whole-way

## Ask in the middle

How can a step become better? The change $y(t + h) - y(t)$ is the integral of the speed over the step. Euler's method takes the speed at the beginning for the whole time. If the speed grows, this is too little. The speed [in the middle of the step][^middle] is too large for one half and too small for the other.

[^middle]: ![middle]
  The area under a curve, once with the height at the beginning and once with the height in the middle. The two small pieces nearly cancel.

But we do not know the place in the middle. So we go there first, with half a step of Euler's method. It is a poor way to go, but we only want to ask for the direction there.

:::atom ana.steps.midpoint | The midpoint method
Let $f$ be twice continuously differentiable, and let $f$ and its first two derivatives be bounded. The method

$$z_{k+1} = z_k + h\,f\bigl(z_k + \tfrac h2f(z_k)\bigr)$$

has the order $2$ for every solution of $y' = f(y)$ on $[0, T]$.
:::

To see it, expand both sides up to $h^2$. From $y' = f(y)$ follows $y'' = f'(y)f(y)$. So the true step begins with

$$y + hf(y) + \tfrac{h^2}{2}f'(y)f(y) ,$$

and the method gives the same three terms, since $f(y + \frac h2f(y)) = f(y) + \frac h2f'(y)f(y) + \cdots$. So the two agree up to $h^2$, and they differ by at most a constant times $h^3$. This is the order $2$.

:::note
*The law of the money* is not bounded: $f(y) = y$ can be as large as one likes. But up to the time $1$ all values stay below $3$, and one can change $f$ far away from there without changing the calculation.
:::

For $y' = y$ one step multiplies by $1 + h + \frac{h^2}{2}$ in place of $e^h$. This was the third column of the table.

## Ask more often

If two questions are better than one, how about three or four? The most famous method asks four times in each step. For the money it multiplies by

$$1 + h + \frac{h^2}{2} + \frac{h^3}{6} + \frac{h^4}{24} ,$$

and with ten steps it gives $2.71828$. The error is about $0.000002$. Euler's method would need more than half a million steps for this.

:::pause
Suppose that each place where a method asks, and also the new value, is the old value plus $h$ times a fixed combination of the answers before. Could such a method, with four questions, have the order $5$ for the money?
+++
No, however clever it is. Read on.
:::

Take $y' = y$ and begin at $1$. The first answer is $1$. The next question is asked at a point $1 + ch$, so the answer has the degree $1$ in $h$ at most. Each further question can raise the degree by one, and the factor $h$ before the sum by one more. So a step with $s$ questions multiplies by a polynomial in $h$ of the degree $s$ at most. For the order $p$ it has to agree with $e^h$ up to the term $\frac{h^p}{p!}$. This term is not $0$. Hence $p \le s$.

:::atom ana.steps.stages | At most one order for each question
Let one step of a method use $s$ values of $f$, each at a point calculated from the ones before it: the point is the old value plus $h$ times a fixed combination of the earlier answers, and the new value has the same form. If it has the order $p$ for the solution $e^t$ of $y' = y$ on $[0, 1]$, then $p \le s$.
:::

::drills order

## Too many steps

Back to the money, now with a poor calculator that keeps [six digits][^six]. We use Euler's method and take more and more steps.

| steps | error |
|---|---|
| $100$ | $0.0134$ |
| $1000$ | $0.0013$ |
| $10\,000$ | $0.0021$ |
| $100\,000$ | $0.2183$ |

[^six]: In each step $z + hz$ is calculated exactly and then rounded to six digits, so numbers between $1$ and $10$ to five places after the point. If two such numbers are equally near, it takes the larger one.

With a hundred thousand steps it is worse than with ten!

:::pause
With $100\,000$ steps the first interest is $0.00001$. How much interest does the calculator add while the value is less than $1.5$? What does it add between $1.5$ and $2.5$?
+++
The interest lies between $0.00001$ and $0.000015$, and the sum has only five places after the point. So it always adds $0.00001$. After half of the steps the value is $1.5$. There the interest is exactly $0.000015$ and is rounded up. From there on it adds $0.00002$, and it ends at exactly $2.5$.
:::

If each step is rounded, a further error of up to $\rho$ is added in each of them. In the proof $Ch^{p+1}$ becomes $Ch^{p+1} + \rho$, and dividing by $h$ gives

$$\frac{e^{LT} - 1}{L}\Bigl(Ch^p + \frac{\rho}{h}\Bigr) .$$

The first part falls with $h$, and the second one grows. So [this bound is best for a certain size of the step][^best]. If $C$ is the same and $\rho$ is small, a method of higher order comes there with far fewer steps. That is its real advantage. The error itself may be luckier than the bound.

::live ana-steps/own-steps

[^best]: ![best]
  The bound $Ch + \frac\rho h$ is smallest where its two parts are equal.

::drills best-step

:::recall guess
What would you now add to your answer?
:::

:::write whole-proof proof | From one step to the whole way
Let $f$ satisfy $|f(x) - f(w)| \le L|x - w|$ for all real $x, w$, with $L > 0$. Let $y' = f(y)$ on $[0, T]$ with $|y''| \le M$, let $h = \frac TN$, $z_0 = y(0)$ and $z_{k+1} = z_k + hf(z_k)$. Prove that $|y(kh) - z_k| \le \frac{M}{2L}(e^{LT} - 1)\,h$ for $k \le N$.
+++ hint
Compare $y((k+1)h)$ first with $y(kh) + hf(y(kh))$, and this with $z_{k+1}$.
+++ hint
$E_{k+1} \le qE_k + \frac M2h^2$ with $q = 1 + hL$. Write out $E_1$, $E_2$, $E_3$.
+++
Let $E_k = |y(kh) - z_k|$. By Taylor's formula $y((k+1)h) = y(kh) + hf(y(kh)) + r$ with $|r| \le \frac M2h^2$. Subtract $z_{k+1} = z_k + hf(z_k)$:
$$\begin{aligned} E_{k+1} &\le E_k + hL\,E_k + \tfrac M2h^2 \\ &= qE_k + \tfrac M2h^2 , \end{aligned}$$
where $q = 1 + hL$.
As $E_0 = 0$, induction gives
$$\begin{aligned} E_k &\le \tfrac M2h^2(1 + q + \cdots + q^{k-1}) \\ &= \tfrac M2h^2 \cdot \frac{q^k - 1}{hL} . \end{aligned}$$
Finally $q^k \le e^{hLk} \le e^{LT}$, since $kh \le T$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To bound a long calculation, look at one step. What does it do to an old error, and what does it add?
- The number of steps costs one power of $h$. If old errors grow by the factor $1 + hL$ at most, and each step adds at most a constant times $h^{p+1}$, then the error at the end is at most a constant times $h^p$.
- To estimate the order of a method, halve the step and look at the factor by which the error falls. This works as long as one power of $h$ dominates the error.
- Once rounding matters, more steps may help or hurt.
- The bound contains $e^{LT}$. For a long time $T$ it says almost nothing, and one has to ask in another way.
:::

## Problems

::problem x.ana.steps.half-step

:::write no-bound proof | A law that lets go
Consider $y' = 2\sqrt{|y|}$ with $y(0) = 0$.

(a) Which values does Euler's method calculate? Is $y(t) = t^2$ a solution for $t \ge 0$?

(b) How does this fit with the theorem on the whole way?
+++ hint
Try to find a number $L$ with $|f(x) - f(0)| \le L|x|$ near $0$.
+++
(a) As $f(0) = 0$, all $z_k$ are $0$, for every step size. And $(t^2)' = 2t = 2\sqrt{t^2}$ for $t \ge 0$, so $t^2$ is a solution. Its values are not approached at all.

(b) The theorem does not apply. For $x > 0$ we have $\frac{|f(x) - f(0)|}{x} = \frac{2}{\sqrt x}$, which has no bound near $0$. So there is no $L$. There are even two solutions from the same start, $0$ and $t^2$, and no method could be near both.
:::
