---
id: ana.integral.fundamental-two
status: draft
reading:
  - id: dev.ana.integral.fundamental-one.broken-milometer
    says: 'From the speed to the distance: what the integral is, and why its derivative gives the function back wherever the function is continuous.'
says: |-
  Let $F$ be a real function that has a derivative at every point from $a$ to $b$, both included, where $a < b$. Let $F'$ be *integrable* on this interval. Then
  $$\int_a^b F'(x)\,dx = F(b) - F(a) .$$
  Whoever adds up all the small changes gets the whole change, and for this one only has to look at the two ends.
needs: 'The [derivative](/atom/ana.deriv.derivative), the [integral](/atom/ana.integral.riemann) with its lower and upper sums, and the [mean value theorem](/atom/ana.deriv.mean-value).'
techniques:
  - name: Let the middle cancel
    says: 'Write each term of a sum as the difference of two neighbours. Then only the first and the last remain.'
  - name: Guess, and check by differentiating
    says: 'It is hard to calculate an integral, and easy to check one. Let $f$ be integrable. A proposal $F$ is right if $F'' = f$ at every point of the interval.'
  - name: Catch a number between two sums
    says: 'If a number lies between every lower and every upper sum, and only one number does, then you know which one it is.'
neighbours:
  stronger:
    items:
      - atom: ana.lebesgue.absolutely-continuous
        name: The theorem for the Lebesgue integral
        says: 'There a derivative almost everywhere is enough, if $F$ is absolutely continuous.'
  weaker:
    items:
      - atom: ana.integral.antiderivative
        name: Continuous functions
        says: 'If $f$ is continuous and $F'' = f$, then the integral of $f$ is $F(b) - F(a)$. This is a case of our theorem. That there always is such an $F$ is something more, and comes from the derivative of the integral.'
  elsewhere:
    items:
      - atom: ana.forms.stokes
        name: Stokes’ theorem
        how: only alike
        says: 'The same idea in more dimensions, for smooth forms on cubes: the integral of a derivative over a cube is an integral over its faces, with signs. In dimension one the faces are the two ends, the last with plus and the first with minus. It does not contain our theorem, because there everything is smooth, and here $F''$ need not even be continuous.'
  confused:
    items:
      - atom: ana.integral.fundamental-one
        name: The derivative of the integral
        says: 'The other order: first integrate up to $x$, then differentiate. At each point where $f$ is continuous one gets $f(x)$ back.'
      - atom: ana.lebesgue.false-staircase
        name: The slope is $0$ almost everywhere, so nothing changes
        says: 'False, even for continuous functions. The devil’s staircase climbs from $0$ to $1$, and has the slope $0$ at all points outside a set of length $0$.'
  next:
    items:
      - atom: ana.integral.parts
        name: Integration by parts and by substitution
        says: 'The product rule and the chain rule, read through this theorem.'
      - atom: ana.integral.taylor
        name: Taylor’s formula with an integral
        says: 'Apply the theorem again and again, and an exact formula for the error comes out.'
---

## How high is the pass?

:::note
![pass]
*The profile of a road.* The steps on the right are the gains on each kilometre. Pushed together, they are as high as the pass above the valley.
:::

Before a mountain stage, cyclists look at a list. For each kilometre, measured on the flat map, it gives the slope.

| Kilometre | slope | gain in height |
| --- | --- | --- |
| first | $4$ percent | $40$ metres |
| second | $7$ percent | $70$ metres |
| third | $-2$ percent | $-20$ metres |
| fourth | $9$ percent | $90$ metres |
| fifth | $5$ percent | $50$ metres |

How much higher is the pass than the valley? Slope times distance is the gain in height, so one adds the last column: $230$ metres.

Of course nobody measures it like this. One takes the height of the pass, $1430$ metres, and the height of the valley, $1200$ metres, and subtracts. The road between them may climb and fall as it likes. For the sum of all gains only the two ends count.

On a real road the slope changes from metre to metre. Let $F(x)$ be the height at the distance $x$. Then $F'(x)$ is the slope, and the sum over the kilometres becomes an integral. The theorem says that both ways to the height agree:
$$\int_a^b F'(x)\,dx = F(b) - F(a) .$$

With mountains the right side is the easy one. In mathematics one mostly needs it the other way round. There a slope is given, and one wants the total. If one measures the slope at finitely many places that are fixed beforehand, the sum need not give it exactly, whatever the places are. But if you find *some* mountain with this slope, you only have to subtract two heights.

| What is measured | its rate of change | the theorem says |
| --- | --- | --- |
| the height of a road | the slope | all gains together are the difference in height |
| the volume $\frac43\pi r^3$ of a ball | the surface $4\pi r^2$ | the volume is made of thin shells |
| the water in a barrel | the inflow minus the outflow | what has come in and not gone out has been added |
| $-\frac1x$ for $x > 0$ | $\frac1{x^2}$ | for $b \ge 1$ the area under $\frac1{x^2}$ from $1$ to $b$ is $1 - \frac1b$ |

::drills apply

## The move it allows

An area is found by guessing a function. (The area is the integral where no value is negative. Elsewhere the parts below the axis count with a minus.) How large is the area under $\frac1{x^2}$ from $1$ to $10$? We look for a mountain whose slope is $\frac1{x^2}$. Try $-\frac1x$: its derivative is $\frac1{x^2}$ at every point of the interval, and this function is continuous there, so it is integrable. So the area is
$$-\frac1{10} - \left(-\frac11\right) = \frac9{10} .$$
We have cut nothing into pieces, and there was no limit. And however far to the right we go, the area is $1 - \frac1b$ and stays below $1$.

One can also read the theorem from right to left. Then it turns a difference into an integral, and integrals are easy to estimate. If $|F'(x)| \le M$ everywhere, and $F'$ is integrable, $F(b)$ and $F(a)$ differ by at most $M(b - a)$. (The mean value theorem gives this bound also if $F'$ is not integrable.) Whoever never drives on a slope of more than $10$ percent does not gain more than $100$ metres on a kilometre.

::drills mountain

## Two proofs

**Every cut at once.** Cut the interval into pieces, at any points $a = x_0 < x_1 < \dots < x_n = b$. The whole change is the sum of the changes on the pieces, since everything between cancels:
$$F(b) - F(a) = \sum_{i=1}^n \bigl(F(x_i) - F(x_{i-1})\bigr) .$$
By the mean value theorem there is a point $\xi_i$ inside the $i$-th piece at which the slope is exactly the average slope of this piece: $F(x_i) - F(x_{i-1}) = F'(\xi_i)(x_i - x_{i-1})$. And $F'(\xi_i)$ lies between the greatest lower bound and the least upper bound of $F'$ on the piece. Add over all pieces. So the number $F(b) - F(a)$ lies between the lower and the upper sum. This holds for *every* cutting. But $F'$ is integrable, and this means that only one number lies between all lower and all upper sums, the integral.

**Two roads with the same slope.** Let $F'$ be continuous. Build a second road, with the height
$$G(x) = \int_a^x F'(t)\,dt .$$
[Its slope at $x$ is $F'(x)$](/atom/ana.integral.fundamental-one), because $F'$ is continuous. So $F$ and $G$ have the same slope everywhere, and $F - G$ has the slope $0$ everywhere. By the mean value theorem it is constant. At $a$ it is $F(a) - 0$, and at $b$ it is $F(b) - \int_a^b F'$. These are equal.

::proofs change-two

:::note
*Twice the mean value theorem.* The first proof uses it on each small piece. The second uses it once, for a function whose slope is $0$.
:::

Both proofs stand on the mean value theorem. It is the only place where something is learned about a function from its slope. But they use the integral in different ways.

The first needs only what an integral *is*: the one number between all sums. So it works for each derivative that is integrable, continuous or not. The point $\xi_i$ is chosen anew for each piece. Nobody has to know where it is.

The second needs what an integral *does*: that it can be differentiated with respect to its upper end. The theorem that says so asks for a continuous $F'$: at a point where $F'$ is not continuous it promises nothing. If there are only finitely many such points, one can still go on, since $F - G$ is continuous and has the slope $0$ at all other points. In general the proof has a gap there. In return it proves more on the way. For any continuous $f$ the function $\int_a^x f$ is a road with the slope $f$. So there always *is* a mountain to be found, even if it cannot be written with the elementary functions, that is, by calculating with powers, roots, $e^x$, logarithms, sines and the like. [This is so for $e^{-x^2}$](/atom/fld.liouville.eg-gaussian). There are other ways to describe it, for instance by an infinite sum.

| If one asks for … | every cut at once | two roads |
| --- | --- | --- |
| a derivative that is integrable but not continuous | holds as it stands | gives no guarantee; it works, for example, if the bad points are finitely many |
| whether each continuous $f$ is the derivative of something | says nothing | says yes |
| what one must know about the integral | what it is | how it changes with its upper end |

::drills inside

## No word can be spared

The first proof, line by line. It needs a derivative only strictly between $a$ and $b$, if $F$ is continuous at the ends too. As $F'$ may then have no value at the ends, take a function $f$ on the whole interval that agrees with $F'$ strictly between and has any values at the ends. These two values do not change the integral. Take a condition away, and say which line falls first.

::bench ana.integral.fundamental-two

The most common mistake is to forget a point. The function $-\frac1x$ has the slope $\frac1{x^2}$ wherever it is defined. But whoever calculates from $-1$ to $1$ gets $-1 - 1 = -2$, a negative number for a function that is positive everywhere. At $0$ there is neither a height nor a slope, and near $0$ the slope has no bound.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write square-roots proof | A sum of a hundred terms
Let $S = 1 + \frac1{\sqrt2} + \frac1{\sqrt3} + \dots + \frac1{\sqrt{100}}$. Show without a calculator that $18 < S < 19$.
+++ hint
Compare $\frac1{\sqrt k}$ with the change of $2\sqrt x$ from $k$ to $k + 1$, and with the change from $k - 1$ to $k$.
+++
The function $2\sqrt x$ has the derivative $\frac1{\sqrt x}$ for $x > 0$, and this becomes smaller as $x$ grows. So for $k \ge 1$
$$2\sqrt{k + 1} - 2\sqrt k = \int_k^{k+1} \frac{dx}{\sqrt x} < \frac1{\sqrt k} ,$$
and for $k \ge 2$
$$\frac1{\sqrt k} < \int_{k-1}^k \frac{dx}{\sqrt x} = 2\sqrt k - 2\sqrt{k - 1} .$$
Add the first inequality for $k = 1, \dots, 100$. In the sum everything between cancels, and $S > 2\sqrt{101} - 2 > 18$. Add the second for $k = 2, \dots, 100$. This gives $S - 1 < 2\sqrt{100} - 2 = 18$, so $S < 19$.
:::

:::write start-at-zero proof | A road that begins at sea level
Let $F$ have a continuous derivative on the interval from $0$ to $1$, and let $F(0) = 0$. Show that
$$\int_0^1 F(x)^2\,dx \le \frac12\int_0^1 F'(x)^2\,dx .$$
+++ hint
Write $F(x)$ as an integral. Then use the inequality of Cauchy and Schwarz for integrals, $\left(\int uv\right)^2 \le \int u^2 \int v^2$.
+++
For $0 \le x \le 1$ we have $F(x) = F(x) - F(0) = \int_0^x F'(t)\,dt$. By the inequality with $u = 1$ and $v = F'$
$$\begin{aligned} F(x)^2 &\le \int_0^x 1\,dt \cdot \int_0^x F'(t)^2\,dt \\ &\le x\int_0^1 F'(t)^2\,dt . \end{aligned}$$
Integrate over $x$ from $0$ to $1$. Since $\int_0^1 x\,dx = \frac12$, this is the claim.
:::

::problem x.ana.integral.mirror
