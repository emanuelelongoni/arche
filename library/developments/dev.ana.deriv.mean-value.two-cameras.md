---
id: dev.ana.deriv.mean-value.two-cameras
title: How does one calculate with slopes, and what do they force?
status: draft
commission: the reading "what-rules" of the inquiry "derivative-first" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.deriv.mean-value.two-cameras/checks/
mathematics: dev.ana.deriv.mean-value.two-cameras/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two cameras hang over a motorway, ten kilometres apart. A car passes the first at noon, and the second four minutes later. This makes $150$ kilometres an hour on average, and $130$ are allowed. The driver gets a fine.

"Nobody has seen my needle at $150$," says the driver. "Perhaps it was at $140$ for some time and at $160$ for the rest. It may have jumped from one to the other."

:::write guess line
Must the needle have stood at exactly $150$ at some moment? Say yes or no, and why you think so, in one line.
:::

Before we can answer, there is a harder question. The cameras know a distance and a time. The needle speaks about one single moment. In a single moment no time passes, and the car does not move. So what does the needle show?

## The best line

Look at the graph of a function near one of its points, and [magnify it][^zoom]. Magnify it again. Many a bent curve looks straighter each time.

[^zoom]: ![zoom]
  The same graph three times around the same point. Each window shows a quarter of the width and a quarter of the height of the one before.

Let us write this down. From $x$ make a step $h$. A straight line would lead to $f(x) + c\,h$, with some number $c$. The function leads somewhere else. Call the error $r(h)$:

$$f(x + h) = f(x) + c\,h + r(h) .$$

A small error is nothing special. If $f$ is continuous, *every* $c$ gives an error that goes to $0$ with $h$. We ask for more. The error shall be [*small compared with the step*][^small], that is, $\frac{r(h)}h$ goes to $0$ if $h$ does.

[^small]: In other words: for every $\varepsilon > 0$ we have $|r(h)| \le \varepsilon|h|$ for all $h$ that are close enough to $0$. In this form nobody divides by $h$, and $h = 0$ is allowed, if $r(0) = 0$.

:::atom ana.deriv.derivative | The slope at a point
A function $f$ on an interval with more than one point has the *slope*, or *derivative*, $c$ at the point $x$ if $f(x + h) = f(x) + c\,h + r(h)$ with an error $r(h)$ that is small compared with $h$. (All $h \ne 0$ are meant for which $x + h$ lies in the interval.) One writes $f'(x) = c$. If $f$ has a slope at every point, then $f'$ is a function as well.
:::

:::aloud
$f'(x)$ | f prime of x
:::

There cannot be two such numbers. If $c$ and $d$ both do it, then $(c - d)\,h$ is the difference of two errors, so it is small compared with $h$. This leaves only $c - d = 0$.

If there is a slope at $x$, the function is continuous there, for $c\,h + r(h)$ goes to $0$.

And this is what the needle shows. Let $f(x)$ be the way that the car has made up to the time $x$. The average speed during the time $h$ is $\frac{f(x + h) - f(x)}h = c + \frac{r(h)}h$. It goes to $c$.

:::pause
Find the slope of $f(x) = x^2$ at $x$, and of $f(x) = \frac1x$ at $x \ne 0$. Write down the errors.
+++
$(x + h)^2 = x^2 + 2x\,h + h^2$. The error $h^2$ is small compared with $h$, for $\frac{h^2}h = h$. So the slope is $2x$.

$\frac1{x + h} - \frac1x = -\frac h{x(x + h)}$. For small $h$ this is about $-\frac h{x^2}$, and the error is
$$\frac h{x^2} - \frac h{x(x + h)} = \frac{h^2}{x^2(x + h)} .$$
Divided by $h$ it is $\frac h{x^2(x + h)}$, and this goes to $0$. So the slope is $-\frac1{x^2}$.
:::

Not every function has a slope everywhere. $|x|$ goes up by $|h|$ on both sides of $0$. No line $c\,h$ follows both, however much one magnifies.

::live ana-deriv/magnify

## Calculating with errors

Let $f$ and $g$ have slopes at $x$. If one adds two errors that are small compared with $h$, or multiplies one by a fixed number, the result is again small compared with $h$. So $f + g$ has the slope $f' + g'$, and $2f$ has the slope $2f'$, and so on for every other number.

For the product $fg$ we do not need any new limits either. We multiply:

$$\bigl(f + f'h + r\bigr)\bigl(g + g'h + s\bigr) = fg + \bigl(f'g + f\,g'\bigr)h + \text{rest} .$$

(Here $f$, $f'$, $g$, $g'$ are the values at $x$, and $r$ and $s$ are the errors.) In the rest stand $f'g'h^2$, and an error times something that is bounded near $x$. All this is small compared with $h$. So the slope of the product is $f'g + fg'$. If you like pictures better, look at [a rectangle that grows][^strips].

[^strips]: ![strips]
  Both sides grow a little. Two strips are added, and one small corner. The corner has two small sides, and is small compared with the step. (The errors $r$ and $s$ are left out.) The same corner appears in [Newton's method](/read/dev.ana.deriv.newton.what-was-dropped).

And one function after the other? First $g$ makes from the step $h$ the step $k = g'(x)\,h + s(h)$. Then $f$ makes from $k$ the step $f'(y)\,k + r(k)$, where $y = g(x)$ and $r(0) = 0$. Put the first into the second:

$$f'(y)\,g'(x)\,h + f'(y)\,s(h) + r(k) .$$

The number before $h$ is what we want. A slope says by which factor small steps are enlarged. *Two enlargements, one after the other, multiply.*

:::pause
Two errors are left. Is $f'(y)\,s(h)$ small compared with $h$? Yes, it is a fixed number times $s(h)$. But $r(k)$ is small compared with $k$. Why also compared with $h$?
+++
Because $|k|$ is at most a fixed multiple of $|h|$. For small $h$ we have $|s(h)| \le |h|$, so the size of $k$ is at most $M|h|$ with $M = |g'(x)| + 1$. In particular $k$ goes to $0$ with $h$. If $h$ is so small that $|r(k)| \le \varepsilon|k|$, then $|r(k)| \le \varepsilon M|h|$. And $\varepsilon$ was as small as we liked.
:::

:::atom ana.deriv.chain | The product and the chain
If $f$ and $g$ have slopes at $x$, then $fg$ has one, and $(fg)' = f'g + fg'$ there. If $g$ has a slope at $x$, and $f$, defined on an interval that contains all values of $g$, has a slope at $g(x)$, then $f(g(x))$ has the slope $f'(g(x)) \cdot g'(x)$.
:::

Many books have a shorter proof of the second rule. With $k = g(x + h) - g(x)$ they write

$$\frac{f(g(x + h)) - f(g(x))}h = \frac{f(g(x) + k) - f(g(x))}k \cdot \frac kh ,$$

and let $h$ go to $0$. It looks convincing. If $g$ is constant near $x$, both sides of the rule are $0$, and one can leave this case aside. But for all the others one needs a claim:

:::atom ana.deriv.false-no-return | Does a function leave its value at once?
If $g$ has a slope at $x$ and is not constant on any interval around $x$, then $g(x + h) \ne g(x)$ for all $h \ne 0$ that are close enough to $0$.
:::

:::pause
Where does the short proof use this? And can you imagine a function for which the claim is false?
+++
It divides by $k$. The function must come back to its old value again and again, as close to $x$ as you like, and still have a slope there. Take $g(0) = 0$ and $g(h) = h^2\sin\frac\pi h$. It [swings between two parabolas][^wiggle], so the slope at $0$ is $0$. And $g\left(\frac1n\right) = 0$ for $n = 1, 2, 3, \dots$
:::

[^wiggle]: ![wiggle]
  Between $h^2$ and $-h^2$ the function swings to and fro, faster and faster.

Our proof never divided by $k$. That is the use of writing errors and not quotients.

Now read a function backwards. If $f$ leads from $x$ to $y$, its *inverse* $f^{-1}$ leads from $y$ back to $x$. If both have slopes, the chain rule says that the two slopes have the product $1$, because one after the other they do nothing.

:::atom ana.deriv.inverse | The slope of the inverse
Let $f$ be continuous for $a \le x \le b$ and take no value twice. Let $x$ be a point between $a$ and $b$ where $f$ has a slope that is not $0$. Then $f^{-1}$ has a slope at $f(x)$, and it is $\frac1{f'(x)}$.
:::

That $f^{-1}$ *has* a slope there needs [a short proof of its own](/atom/ana.deriv.inverse.proof). For example, for numbers that are not negative the square takes no value twice, and its slope is $2x$. So for $x > 0$ the root has at $x^2$ the slope $\frac1{2x}$.

:::aloud
$f^{-1}$ | f inverse, or: the inverse of f
:::

These are the rules. They ask for no idea, and a computer can apply them. For polynomials there is a formula, $x^n$ has the slope $nx^{n - 1}$ for $n = 1, 2, 3, \dots$, and it makes sense even where no number is small. [In every field](/read/dev.fld.embeddings.perfect.roots-coincide), that is, wherever one can calculate with the four operations, the rules still hold for it, and it tells which zeros of a polynomial are zeros more than once.

::drills rules

:::write twice proof | More than once
The slope of $f'$ is written $f''$, the slope of $f''$ is written $f'''$, and after $n$ slopes one writes $f^{(n)}$, with $f^{(0)} = f$. Suppose that all these exist.

1. Calculate $(fg)''$ and $(fg)'''$.
2. Which numbers stand before the products? Find the rule for the $n$-th slope of $fg$, and say why these numbers appear.
3. Use it to find the hundredth slope of $x^2e^x$. (All you need to know is that $e^x$ is its own slope.)
+++ hint
Each time one takes a slope, it falls on one of the two factors.
+++
1. $(fg)'' = f''g + 2f'g' + fg''$ and $(fg)''' = f'''g + 3f''g' + 3f'g'' + fg'''$.
2. The numbers are those of $(a + b)^n$. One takes a slope $n$ times, and each time chooses the factor on which it falls. The product in which $f$ was chosen $k$ times arises in $\binom nk$ ways. So [the rule](/atom/ana.deriv.leibniz) is $(fg)^{(n)} = \sum_{k = 0}^n \binom nk f^{(k)}g^{(n - k)}$. The same numbers appear if one [shares out $n$ objects with names between two boxes](/read/dev.comb.genfun.labelled.names-change).
3. $x^2$ has the slopes $2x$, $2$, $0$, $0, \dots$ So only three products remain: $x^2e^x + 100 \cdot 2x\,e^x + 4950 \cdot 2\,e^x = (x^2 + 200x + 9900)\,e^x$.
:::

## From a point to a road

Back to the driver. All the rules speak about *one* point and steps that go to $0$. The cameras speak about ten kilometres. The rules alone do not cross this gap. We shall *find* a moment. For this we look for a moment that stands out.

Where is a slope special? At the top. A function that is continuous for $a \le x \le b$ [has a highest point][^top]. Suppose that it lies inside, not at an end.

[^top]: That is, a point at which it has [its largest value](/atom/ana.cont.extreme). Here it matters that [the line has no gaps](/read/dev.ana.line.supremum.the-missing-border). In the same way there is a lowest point.

:::pause
What can the slope at such a point be, if there is one? Look at steps to the right and at steps to the left.
+++
No step leads higher. For $h > 0$ the quotient $\frac{f(x + h) - f(x)}h$ is not positive, so its limit is not positive. For $h < 0$ it is not negative, and neither is its limit. So the slope is $0$.
:::

:::atom ana.deriv.rolle | Who comes back was level
Let $a < b$, let $f$ be continuous for $a \le x \le b$, with a slope at every point between $a$ and $b$, and let $f(a) = f(b)$. Then there is a point between $a$ and $b$ at which the slope is $0$.
:::

:::pause
The highest point may be at an end. Finish the proof.
+++
If a highest point lies inside, we have seen that the slope is $0$ there. For a lowest point the same argument works with the signs exchanged. Now suppose that a highest and a lowest point are both at an end. The two ends have the same value. So the largest value is the smallest, $f$ is constant, and the slope is $0$ everywhere inside.
:::

And now the driver. Let us suppose that the car has a speed at every moment between the cameras. Imagine a second car that passes both cameras together with the first, and drives at a constant $150$. [Watch the distance][^road] from the second car to the first, positive if the first is ahead. At the first camera it is $0$, and at the second it is $0$ again. So at some moment its slope was $0$. At this moment both cars had the same speed. The needle stood at $150$, exactly.

[^road]: ![road]
  Time goes to the right, the way upwards. The curve is the first car, the straight line the second. At two moments the slope of the curve is that of the line. The red pieces are the tangents there.

:::atom ana.deriv.mean-value | The mean value theorem
Let $a < b$, and let $f$ be continuous for $a \le x \le b$, with a slope at every point between $a$ and $b$. Then there is a point $t$ between $a$ and $b$ with

$$f'(t) = \frac{f(b) - f(a)}{b - a} .$$
:::

The proof is the story of the two cars. Subtract from $f$ the straight line that has the same values at $a$ and at $b$. The difference is $0$ at both ends, so somewhere between them its slope is $0$. There $f'$ is the slope of the line.

And if the needle really jumps from $140$ to $160$? Then at the moment of the jump the car has no speed. Its way has a kink there, like $|x|$, and our theorem says nothing. But a car with a speed at every moment cannot do this. Note that we never asked that the speed is continuous. Still, [it skips no value][^darboux]. That is a theorem of its own.

[^darboux]: [Darboux's theorem](/atom/ana.deriv.darboux).

::live ana-deriv/drive

:::recall guess
Yes, if the car has a speed at every moment between the cameras, as real cars do. Nobody has to have looked.
:::

The theorem says that there is a moment. It does not say which. Mostly this does not matter. If you know that a slope is nowhere larger than $3$, then the average slope is not larger than $3$ either, wherever the point may be.

::drills road

:::write walkers proof | A walk in the plane
A walker goes from $A$ to $B$ in the plane, from the time $a$ to the time $b$. At the time $t$ they are at the point $(g(t), f(t))$, and both functions have slopes at every moment. So the velocity is the pair $(g'(t), f'(t))$.

1. Let $A \ne B$. Show that at some moment the velocity is parallel to the straight way from $A$ to $B$, or zero.
2. The walker goes round a lake and comes back to the start, so $A = B$. What is the average velocity? Must there be a moment at which the walker had it?
+++ hint
How far is the walker from the straight line through $A$ and $B$? In the first part you may use $(f(b) - f(a))\,g(t) - (g(b) - g(a))\,f(t)$.
+++
1. The function in the hint has the same value at $a$ and at $b$, namely $f(b)g(a) - g(b)f(a)$. So at some $t$ between them its slope is $0$: $(f(b) - f(a))\,g'(t) = (g(b) - g(a))\,f'(t)$. As $A \ne B$, this says that $(g'(t), f'(t))$ is a multiple of $(g(b) - g(a), f(b) - f(a))$.
2. The average velocity is zero. And no, there need not be such a moment. Whoever walks round a circular lake with a constant speed that is not zero never stands still. Each coordinate for itself has a moment with the slope $0$, but not at the same time.
:::

## How it hangs together

::proofs two-halves

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The slope of a function at a point is the number $c$ for which $f(x) + c\,h$ differs from $f(x + h)$ only by something small compared with $h$.
- The rules for slopes come from calculating with such errors. For a function of a function the slopes are multiplied, each taken at its own point. Do not divide by a step that may be $0$.
- At a highest or lowest point inside an interval the slope is $0$, if there is a slope.
- If a function is continuous on a closed interval and has a slope at every point inside, then its average slope is its slope somewhere inside. One does not learn where.
- To compare a function with a line, subtract the line.
:::

## Problems

:::write means proof | Which moment?
Let $0 < a < b$. The mean value theorem gives a point between $a$ and $b$. Sometimes one can calculate it.

1. Which point is it for $f(x) = x^2$? And for $f(x) = \frac1x$?
2. Show without the theorem that both lie between $a$ and $b$.
3. If there is only one such point, the function gives a *mean* of $a$ and $b$, a number between them. Which means come from $x^3$ and from $\sqrt x$? In which order do the four means stand for $a = 1$ and $b = 4$?
+++ hint
$\frac1b - \frac1a = -\frac{b - a}{ab}$.
+++
1. For $x^2$: $\frac{b^2 - a^2}{b - a} = a + b = 2x$, so $x = \frac{a + b}2$, always the middle. For $\frac1x$: $-\frac1{ab} = -\frac1{x^2}$, so $x = \sqrt{ab}$.
2. $2a < a + b < 2b$ and $a^2 < ab < b^2$.
3. For $x^3$: $a^2 + ab + b^2 = 3x^2$, so $x = \sqrt{\frac{a^2 + ab + b^2}3}$. For $\sqrt x$: $\frac1{\sqrt a + \sqrt b} = \frac1{2\sqrt x}$, so $x = \left(\frac{\sqrt a + \sqrt b}2\right)^2$. For $1$ and $4$ we get $2$ from $\frac1x$, then $2.25$ from $\sqrt x$, $2.5$ from $x^2$, and $\sqrt7 = 2.64\dots$ from $x^3$.
:::

:::write meetings proof | How often do they meet?
Let $p$ be a polynomial of degree at most $n$, with real coefficients. Find a bound for the number of real solutions of $e^x = p(x)$. Begin with $n = 0$ and $n = 1$.
+++ hint
Between two zeros of a function lies a zero of its slope. What is left of $e^x - p(x)$ after many slopes?
+++
At most $n + 1$. Let $f(x) = e^x - p(x)$. If $f$ has $m + 1$ different zeros, then between each two neighbours there is a zero of $f'$, so $f'$ has at least $m$. If $f$ had $n + 2$ zeros, then the slope taken $n + 1$ times would have at least one. But this is $e^x$, because nothing is left of $p$. And $e^x$ is never $0$. (So it is written [in the library](/atom/x.ana.deriv.exponential-and-polynomial.solution).)

The bound is reached. $e^x = 1$ has $1$ solution and $e^x = 1 + 2x$ has $2$. And for every $n$ there is a polynomial of degree at most $n$ through $n + 1$ points of the graph of $e^x$.
:::
