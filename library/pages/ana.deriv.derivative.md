---
id: ana.deriv.derivative
status: draft
reading:
  - id: dev.ana.deriv.sign.under-your-feet
    says: What the slopes at all single points say about the whole way.
  - id: dev.ana.deriv.newton.what-was-dropped
    says: How one solves equations by putting a line in the place of a curve.
  - id: dev.ana.linearise.derivative.step-that-vanished
    says: The same question for functions of several numbers, and for matrices.
says: |-
  Let $f$ be a real function on an interval with more than one point, and $x$ a point of it. The number $c$ is the **derivative** of $f$ at $x$, written $f'(x) = c$, if

  $$f(x + h) = f(x) + c\,h + r(h) \quad \text{with} \quad \frac{r(h)}h \to 0 .$$

  In words: near $x$ the function is a line of slope $c$, up to an error that is small *even compared with the step $h$*.
needs: 'What it means that a quantity tends to a limit for $h \to 0$; here always with $h \ne 0$, and $x + h$ in the interval. *Differentiable at $x$* means that there is such a $c$. A function is *continuous* at $x$ if $f(x + h) \to f(x)$. The *slope* of the line $y = ax + b$ is $a$. The derivative is also called the slope of $f$ at $x$, and the line through this point of the graph with this slope is the *tangent*. One example uses the sine.'
techniques:
  - name: Put the line in the place of the function
    says: 'Write $f(x + h)$ as $f(x) + f''(x)\,h$ plus an error, do this for all functions that occur, and multiply out. What is small compared with $h$ goes into the error. What stands before $h$ is the derivative.'
  - atom: ana.deriv.rolle.proof
    name: Look where the function is largest or smallest
    says: 'If $f$ has a derivative at $x$, if $f(x)$ is a largest or a smallest value, and if one can go from $x$ to both sides, then $f''(x) = 0$. For with another slope the function would be larger on one side and smaller on the other.'
  - name: Work out what is left over
    says: 'To show that $f''(x) = c$, calculate $f(x + h) - f(x) - c\,h$, and compare it with $h$. Often its absolute value is at most a fixed multiple of $h^2$ for small $h$, and one is done.'
neighbours:
  same:
    items:
      - name: A limit of quotients
        says: 'The number $\frac{f(x + h) - f(x)}h$ tends to $c$ for $h \to 0$. It is $c + \frac{r(h)}h$.'
      - name: A quotient without a gap
        says: 'There is a function $q$, continuous at $0$, with $f(x + h) = f(x) + q(h)\,h$ for all $h$ that are allowed, and $c = q(0)$. Here nothing is divided, and $h = 0$ is allowed.'
  stronger:
    items:
      - atom: ana.linearise.derivative
        name: The derivative as a linear map
        says: 'For functions of several numbers $c\,h$ becomes $Ah$, where the rule $A$ respects sums and multiples of steps. The sentence of the definition stays. What is lost is the quotient, since one cannot divide by a vector.'
  weaker:
    items:
      - name: A function whose graph is a line
        says: 'If $f(x) = ax + b$, there is no error at all, and $f''(x) = a$ everywhere.'
  elsewhere:
    items:
      - atom: ring.multiple.derivative
        name: The derivative of a polynomial, in algebra
        how: 'the same rule, with $\varepsilon^2 = 0$ in place of “small”'
        says: 'Calculate with a new symbol $\varepsilon$ whose square is $0$. Multiply out: $(x + \varepsilon)^n = x^n + n\,x^{n-1}\varepsilon$. So $f(x + \varepsilon) = f(x) + f''(x)\,\varepsilon$ for each polynomial $f$, without any error. Take $n \ge 1$; a constant has the derivative $0$. The reason: in the product of $n$ brackets $x + \varepsilon$ only the terms with no $\varepsilon$ or one $\varepsilon$ are left, and there are $n$ of the second kind. This works in every commutative ring, also where nothing is near to anything. The link has the rule for $f''$, for coefficients in a field.'
      - atom: ring.differentials.derivation
        name: Derivations
        how: keeps the product rule and forgets the limits
        says: 'A map $D$ with $D(uv) = u\,D(v) + v\,D(u)$ and $D(u + v) = D(u) + D(v)$. The derivative is one. It takes the functions on an interval that can be differentiated everywhere to functions on this interval, but $f''$ need not have a derivative itself: for $f(x) = x|x|$ it is $2|x|$. In algebra one also names the elements that $D$ has to send to $0$. Here these are the constants.'
  confused:
    items:
      - atom: ana.deriv.nowhere
        name: A continuous function
        says: 'If $f''(x)$ exists, then $f$ is continuous at $x$. Not conversely: there are continuous functions that have no derivative at any point.'
      - atom: ana.deriv.false-local-increase
        name: A function that increases near $x$
        says: 'From $f''(x) > 0$ follows that $f$ is larger just after $x$ than at $x$, and smaller just before. It does not follow that $f$ increases in some interval around $x$.'
      - name: A symmetric quotient
        says: 'If $f''(x) = c$ and $x$ is not an end of the interval, then $\frac{f(x + h) - f(x - h)}{2h} \to c$ as well. Not conversely: for $f(x) = |x|$ at $0$ this quotient is always $0$.'
  next:
    items:
      - atom: ana.deriv.chain
        name: The chain rule and the product rule
        says: 'Let $g$ have a derivative at $x$, and let $f$ be defined on an interval that contains all values of $g$ and have a derivative at $g(x)$. Then the slopes are multiplied: $(f \circ g)''(x) = f''(g(x))\,g''(x)$. Here $f \circ g$ means: first $g$, then $f$.'
      - atom: ana.deriv.mean-value
        name: The mean value theorem
        says: If a function is continuous from one point to another and has a derivative everywhere between them, then its average slope between the two is its slope at some point between them. This leads from single points to whole intervals.
      - atom: ana.deriv.taylor
        name: Taylor's theorem
        says: 'If one does not want a line but a curve of degree $2$, $3$, and so on, the derivative of the derivative, and so on, say which, as far as they exist. For the error these numbers at the one point are not enough. The theorem writes it with one derivative more, taken at some place between. If you have a bound for that derivative on the way, you have one for the error.'
---

## How fast are you now?

:::note
![overtaking]
*Time to the right, distance upwards.* The red line is your way. The straight lines are cars with steady speeds that are level with you now. The steep ones overtake you, the flat ones are overtaken.
:::

You drive on a motorway, and somebody takes a photo of your car. How fast is the car on the photo? In this one moment it moves $0$ metres in $0$ seconds. The photo of a parked car looks the same. And still the needle in your car shows a number *now*. What does it say?

Look at the other lanes. Suppose that in each of them somebody drives with a steady speed, and that right now all of them are level with you. Those who are faster than you overtake: a moment ago they were behind you, and in a moment they will be ahead. Those who are slower are overtaken. So your speed now is **the border between those who overtake you and those whom you overtake**. For this nobody has to divide by a time of $0$ seconds. One only has to know who is ahead, just before and just after.

The definition above says the same with an error. Near this moment your way is nearly that of a steady car, and the distance between the two of you is small, even compared with the short time that has passed.

It need not be cars. In the table something grows with a number $x$, and one asks how fast.

| What grows with $x$ | its value | how fast it grows at $x$ |
| --- | --- | --- |
| the way of a falling stone, in metres after $x$ seconds, roughly | $5x^2$ | $10x$ |
| the area of a square with the side $x$ | $x^2$ | $2x$, the length of two sides |
| the area of a disc with the radius $x$ | $\pi x^2$ | $2\pi x$, the length of the edge |
| the volume of a ball with the radius $x$ | $\tfrac43 \pi x^3$ | $4 \pi x^2$, the area of the surface |
| the height above the axle, on a wheel of radius $1$ that turns by the angle $x$, of a point that begins level with the axle and rises (angles in radians) | $\sin x$ | at $x = 0$: $1$ |
| the distance from the house, on a street that passes it at $x = 0$ | $\lvert x \rvert$ | at $x = 0$: there is no such number |

In the last line you walk towards the house and then away from it. Just before $0$ the distance changes with the speed $-1$, just after it with the speed $1$. No steady car does both. The first four lines can be checked after the next section. The fifth says that $\frac{\sin h}h \to 1$.

::drills speed

## The move it allows

:::note
![ring]
*Unroll the ring.* (The strip is drawn shorter than it is.) It is nearly a strip of length $2\pi r$ and width $h$. What this forgets has the area $\pi h^2$.
:::

Why does the area of a disc grow with the length of its edge? Let the radius grow from $r$ to $r + h$. Then

$$\pi (r + h)^2 = \pi r^2 + 2 \pi r \cdot h + \pi h^2 .$$

The last term is the error. Divided by $h$ it is $\pi h$, and this tends to $0$. So it does not count, and $2 \pi r$ is the derivative.

This is the move: **near one point put the line in the place of the function, and calculate with the line**. What do two functions do when they are multiplied? Let both be defined on the same interval and have a derivative at $x$. Write $f$ and $g$ for the values at $x$, and $f'$ and $g'$ for the slopes there. Up to errors that are small compared with $h$, the product at $x + h$ is

$$\begin{aligned}
(f + f'h)(g + g'h) &= fg + (f'g + fg')\,h \\
&\quad + f'g'\,h^2 .
\end{aligned}$$

The last term goes into the error. So do the errors of $f$ and $g$ after multiplying: such an error is small compared with $h$, and it is multiplied by something that stays bounded. So the slope of the product is $f'g + fg'$. Nobody has to remember this rule who can multiply out.

The move also gives numbers. The root has the slope $\frac1{2\sqrt x}$ at $x > 0$, since $\frac{\sqrt{x + h} - \sqrt x}h = \frac1{\sqrt{x + h} + \sqrt x}$. At $x = 100$ this is $\frac1{20}$, so $\sqrt{101}$ is about $10 + \frac1{20} = 10.05$. In truth it is $10.04987\dots$ How far one may trust such a number, the derivative alone does not say. It only promises that the error is small compared with the step if the step is small enough.

:::pause
Let $f(x)$ be the smallest value of $f$, and let $f$ have a derivative at $x$. One can go from $x$ to both sides. What is $f'(x)$?
+++
It is $0$. If the slope were positive, then $f$ would be smaller just before $x$: the term $f'(x)\,h$ is negative there, and the error is too small to make up for it. If the slope were negative, $f$ would be smaller just after $x$.
:::

::drills line

## Why this is the right definition

:::write right-one line
Among all lines through a point of the graph we want the *best* one, the line that is nearest to the function near this point. What could “nearest near this point” mean, if at every single place another line may be nearer? Guess in one line.
:::

:::note
![zoom]
*Under the glass.* A curve near one of its points, enlarged five times, and again five times. More and more it looks like one line.
:::

The definition speaks of an error that is small compared with $h$. Why compared with $h$, and not with $h^2$, or simply small? Let us say only what we want: one line is to *win* against each other line. That is, near the point it is nowhere farther from the function than the other line. How near one has to be may depend on the other line.

:::claim best | The best line, and the border between overtaking and being overtaken
Let $f$ be a real function on an open interval that contains $x$, and $c$ a real number. The following are equivalent.

(a) $f'(x) = c$.

(b) The line with the slope $c$ wins against each other line through the same point: for each number $b \ne c$ there is $\delta > 0$ such that for all $h$ with $|h| < \delta$

$$|f(x + h) - f(x) - c\,h| \le |f(x + h) - f(x) - b\,h| .$$

(c) For each $b > c$ there is $\delta > 0$ with $f(x + h) < f(x) + b\,h$ for $0 < h < \delta$, and $f(x + h) > f(x) + b\,h$ for $-\delta < h < 0$. For each $b < c$ there is $\delta > 0$ with the opposite inequalities.
+++
For $h \ne 0$ let $u(h) = \frac{f(x + h) - f(x)}h$. This is the slope that one measures with the step $h$. Statement (a) says that $u(h) \to c$.

*(a) and (c).* Divide the inequalities in (c) by $h$. For negative $h$ they turn round. So (c) says: for each $b > c$ one has $u(h) < b$ for all $h \ne 0$ that are small enough, and for each $b < c$ one has $u(h) > b$. That is $u(h) \to c$: take $b = c + \varepsilon$ and $b = c - \varepsilon$.

*(a) and (b).* Divide (b) by $|h|$. It says $|u(h) - c| \le |u(h) - b|$, that is, $u(h)$ is at least as near to $c$ as to $b$. For $b > c$ this means $u(h) \le \frac{b + c}2$, and for $b < c$ it means $u(h) \ge \frac{b + c}2$. The middle $\frac{b + c}2$ can be any number except $c$. So (b) says: for each $m > c$ one has $u(h) \le m$ for small $h \ne 0$, and for each $m < c$ one has $u(h) \ge m$. This is again $u(h) \to c$.
:::

So nobody has to know in advance how small the error should be. The wish for a line that wins against each other line leads to exactly this measure, and to no other. And (c) is the motorway: the steady cars that are faster than $c$ overtake, and those that are slower are overtaken.

:::recall right-one
This was your guess.
:::

Now change the words.

| What if one had said … | What one gets |
| --- | --- |
| “the value of $\frac{f(x + h) - f(x)}h$ for $h = 0$” | $\frac00$, the photo of the car. Every number $c$ satisfies $c \cdot 0 = 0$. |
| “the error tends to $0$” | too little. If $f$ is continuous at $x$, this holds for every slope $c$. |
| “the error is at most a fixed multiple of $h^2$ for small $h$” | too much. For $f(x) = x \sqrt{\lvert x \rvert}$ at $0$ the quotient is $\sqrt{\lvert h \rvert}$ and tends to $0$. So the line of slope $0$ wins against all others, and still the error is larger. |
| “the line that has only this one point in common with the graph” | something else. The curve $y = x^3$ and its tangent at $1$ meet again at $-2$. And a vertical line meets $y = x^2$ only once. |
| “the limit of the quotients for $h = 1, \tfrac12, \tfrac13, \dots$” | too little. Let $f(x) = x \sin\frac\pi x$ and $f(0) = 0$. At $0$ all these quotients are $0$. For $h = \tfrac25, \tfrac29, \tfrac2{13}, \dots$ the quotient is $1$. |

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write square-close proof | A function that hardly changes
Let $f : \mathbb R \to \mathbb R$ satisfy $|f(y) - f(x)| \le (y - x)^2$ for all $x$ and $y$. What is $f'(x)$? Show that $f$ is constant. Can you do it without any theorem on derivatives?
+++ hint
To go from $x$ to $y$, one may stop on the way. How large can the change be if one makes $n$ equal steps?
+++
The quotient $\frac{f(x + h) - f(x)}h$ has at most the absolute value $|h|$. So $f'(x) = 0$ everywhere. A function on the line with the derivative $0$ everywhere is [constant](/atom/ana.deriv.sign).

Without the theorem: go from $x$ to $y$ in $n$ equal steps. Each has the length $\frac{|y - x|}n$ and changes the value by at most $\frac{(y - x)^2}{n^2}$. All $n$ together change it by at most $\frac{(y - x)^2}n$. This holds for every $n$. So $f(y) = f(x)$.
:::

:::write one-over proof | A rule for nothing?
Let $f$ have a derivative at $x$, and let $f(x) \ne 0$. Somebody writes $g = \frac1f$, takes the product rule for $f \cdot g = 1$, and gets $f'(x)\,g(x) + f(x)\,g'(x) = 0$, so $g'(x) = -\frac{f'(x)}{f(x)^2}$. The result is right. What has not been shown? Close the gap.
+++ hint
The product rule speaks of two functions that have a derivative.
+++
It was not shown that $g$ has a derivative at $x$ at all. Only if it has one, the calculation says which.

To close the gap, note first that $f$ is continuous at $x$, since $f(x + h) - f(x) = f'(x)\,h + r(h) \to 0$. So $f(x + h) \ne 0$ for all small $h$. For these with $h \ne 0$

$$\frac{g(x + h) - g(x)}h = \frac{f(x) - f(x + h)}{h\,f(x + h)\,f(x)} = -\frac{f(x + h) - f(x)}h \cdot \frac1{f(x + h)\,f(x)} .$$

For $h \to 0$ the first factor with its sign tends to $-f'(x)$ and the second to $\frac1{f(x)^2}$. So the derivative exists, and it has the value that the product rule foretold.
:::

::problem x.ana.deriv.own-derivative
