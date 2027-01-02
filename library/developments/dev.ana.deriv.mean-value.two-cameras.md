---
id: dev.ana.deriv.mean-value.two-cameras
title: What is left of an average in a single moment?
status: draft
commission: the reading "what-rules" of the inquiry "derivative-first" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.deriv.mean-value.two-cameras/checks/
mathematics: dev.ana.deriv.mean-value.two-cameras/mathematics.yaml
raised: 2027-01-02
mathematics-changed: yes
assumes: []
---

Two cameras hang over a motorway, ten kilometres apart. A car passes the first at noon, and the second four minutes later. This makes $150$ kilometres an hour on average, and $130$ are allowed. The driver gets a fine.

"You have two photographs," says the driver, "and in neither of them does anything move. At which moment was I too fast?"

Nobody can say. Nobody has seen the needle. And still it seems clear that there was such a moment. How can two photographs know this? The average belongs to four minutes. The needle belongs to a moment, and in a moment no time passes at all.

## Halve the time

The car has recorded its own way, and you may ask it where it was at any moment you like. Ask for the middle, 12:02. Suppose that it was four kilometres behind the first camera. Then it [drove at $120$][^halves] on average in the first two minutes, and at $180$ in the last two.

[^halves]: ![halves]
  The time to the right, the way upwards. The steeper a line, the faster the car. The curve is the way of the car, and the red lines are the averages of the two halves.

:::pause no
Could the car have given an answer with which both halves are slower than $150$?
+++
No. In two minutes at less than $150$ the car makes less than five kilometres. Two such halves make less than ten.
:::

*The two halves cannot both be slower than the whole.* Nobody knows beforehand which one is not. But in one of them the average is again at least $150$. And this half is again a pair of photographs, now two minutes apart. So ask for its middle, and keep a half that is not slower. One minute is left, then half a minute, then a quarter. After ten questions less than a quarter of a second is left, and the average is still at least $150$.

::live ana-deriv/chase

What do we meet at the end of the hunt? If the needle moves smoothly, the averages settle. From some step on they hardly change, and the number to which they go should be what the needle shows.

But a second car drives at $120$ for the first $80$ seconds, and at $165$ for the rest. This also makes ten kilometres in four minutes. The hunt catches it at once, for in the second half it drives at $165$ all the time. But leave the rule for a moment, and follow 12:01:20, when the needle jumps. This moment cuts the four minutes one to two. In the half that contains it, it cuts two to one, in the next one again one to two, and so on. So the averages are $150, 135, 150, 135, \dots$, and they do so for ever. At this moment there is nothing that the needle could show.

So before we can say that somebody was too fast *at a moment*, we have to say what it means that a car has a speed there.

::drills halves

## What is left at a moment

Let $f(x)$ be the way that the car has made up to the time $x$. Hold $x$ fast, and make a step $h$ from there. If the averages settle at a number $c$, the car gets about $c\,h$ farther. Call the error $r(h)$:

$$f(x + h) = f(x) + c\,h + r(h) .$$

A small error is nothing special. If $f$ is [continuous][^continuous], *every* $c$ gives an error that goes to $0$ with $h$. We ask for more. The error shall be [*small compared with the step*][^small], that is, $\frac{r(h)}h$ goes to $0$ if $h$ does.

[^continuous]: If the step is small enough, the value changes by as little as we like. More about this in [the race of three kilometres](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran).

[^small]: In other words: for every $\varepsilon > 0$ we have $|r(h)| \le \varepsilon|h|$ for all $h$ that are close enough to $0$. In this form nobody divides by $h$, and $h = 0$ is allowed, if $r(0) = 0$.

:::atom ana.deriv.derivative | The slope at a point
A function $f$ on an interval with more than one point has the *slope*, or *derivative*, $c$ at the point $x$ if $f(x + h) = f(x) + c\,h + r(h)$ with an error $r(h)$ that is small compared with $h$. (All $h \ne 0$ are meant for which $x + h$ lies in the interval.) One writes $f'(x) = c$. If $f$ has a slope at every point, then $f'$ is a function as well.
:::

There cannot be two such numbers. If $c$ and $d$ both do it, then $(c - d)\,h$ is the difference of two errors, so it is small compared with $h$. This leaves only $c - d = 0$.

If there is a slope at $x$, the function is continuous there, for $c\,h + r(h)$ goes to $0$.

And the average from $x$ to $x + h$ is $\frac{f(x + h) - f(x)}h = c + \frac{r(h)}h$. It goes to $c$. For a car we call this number its speed at the moment $x$, and we take it that the needle shows it.

:::pause
Find the slope of $f(x) = x^2$ at $x$, and of $f(x) = \frac1x$ at $x \ne 0$. Write down the errors.
+++
$(x + h)^2 = x^2 + 2x\,h + h^2$. The error $h^2$ is small compared with $h$, for $\frac{h^2}h = h$. So the slope is $2x$.

$\frac1{x + h} - \frac1x = -\frac h{x(x + h)}$. For small $h$ this is about $-\frac h{x^2}$, and the error is
$$\frac h{x^2} - \frac h{x(x + h)} = \frac{h^2}{x^2(x + h)} .$$
Divided by $h$ it is $\frac h{x^2(x + h)}$, and this goes to $0$. So the slope is $-\frac1{x^2}$.
:::

Seen through a magnifying glass, the graph near $x$ comes closer and closer to the line with the slope $c$. Here are two graphs that look alike at first. Does each of them have a slope in the middle?

::live ana-deriv/magnify

A corner is not a matter of looking. The graph of $|x|$ goes up by $|h|$ on both sides of $0$. No line $c\,h$ follows both, however much one magnifies. So $|x|$ has no slope at $0$. A bend may look like a corner for a long time, and have a slope all the same.

One thing is missing before we can go back to the hunt. In the hunt the moment need not be an end of the span. It may lie [anywhere in it][^around]. Let the span go from $u$ to $v$, with $u \le x \le v$ and $u < v$. Then

$$\begin{aligned}f(v) - f(u) = {}&c\,(v - u) \\ &+ r(v - x) - r(u - x) .\end{aligned}$$

[^around]: ![around]
  The line with the slope $c$ through the point at $x$. The red pieces are the two errors, at the two ends of the span.

If the span is short enough, the two errors are at most $\varepsilon(v - x)$ and $\varepsilon(x - u)$ in size. But these two pieces make up the span. So together the errors are at most $\varepsilon(v - u)$, and the average from $u$ to $v$ differs from $c$ by at most $\varepsilon$.

*If spans close on a moment that lies in all of them, their averages go to the slope at this moment, if it has one.*

:::pause
Must the moment lie in the span? Let $g(0) = 0$ and $g(h) = h^2\sin\frac\pi h$ for $h \ne 0$. What is the slope at $0$? And what is the average slope from $\frac1{n + \frac12}$ to $\frac1n$, for $n = 1, 2, 3, \dots$?
+++
The size of $g(h)$ is at most $h^2$, so the slope at $0$ is $0$. At $\frac1n$ the value is $0$, and at $\frac1{n + \frac12}$ it is $\frac1{(n + \frac12)^2}$ or the same with a minus sign, in turn. The span has the length $\frac1n - \frac1{n + \frac12} = \frac{1}{2n(n + \frac12)}$. So the size of the average slope is $\frac{2n}{n + \frac12}$. It goes to $2$, and the signs alternate.
:::

So we cannot do without this condition. Here spans *beside* $0$ come as close to it as one likes, and their averages still do not [go to the slope][^wiggle] at $0$.

[^wiggle]: ![wiggle]
  Between $h^2$ and $-h^2$ the function swings to and fro, faster and faster.

## Caught

Now the hunt is a proof.

> **Not faster, not farther.** Let $a < b$, and let $f$ be continuous for $a \le x \le b$, with a slope at every point between $a$ and $b$. If no slope is larger than $M$, then $f(b) - f(a) \le M\,(b - a)$.

A car that is never faster than $130$ gets at most $8\tfrac23$ kilometres far in four minutes. This one got ten. So if it had a speed at every moment, then at some moment the needle stood above $130$.

:::pause
Finish the hunt. Suppose that the average from $a$ to $b$ is larger than $M$. What do the halves lead to, and what is the slope there?
+++
They lead to a point that lies in all the spans. There the slope is the limit of their averages. Each of these is at least as large as the first one, so the slope is larger than $M$. One thing needs care: this point must not be $a$ or $b$, for there we know nothing about a slope.
:::

*Proof.* Suppose that the average from $a$ to $b$ is larger than $M$. Begin a little after $a$ and end a little before $b$. As $f$ is continuous, the average changes as little as we like. So there are $u$ and $v$ with $a < u < v < b$ and an average $m$ from $u$ to $v$ that is still larger than $M$.

Now halve, and always keep a half whose average is at least that of the whole. We get spans, one inside the other, with averages that are all at least $m$, and their lengths go to $0$. The line has no gaps, so [there is a point $t$ that lies in all of them][^nested]. It lies between $a$ and $b$, and so $f$ has a slope there. The averages go to $f'(t)$. So $f'(t) \ge m > M$, and this was excluded. $\blacksquare$

[^nested]: Closed intervals, each inside the one before, [have a point in common](/read/dev.ana.line.supremum.the-missing-border).

*Halving cannot lose an excess. If the last moment has a slope, the excess is in it.*

If no slope is smaller than $K$, then in the same way $f(b) - f(a) \ge K\,(b - a)$, for this is the theorem for $-f$ and $-K$. And if all slopes lie between $-M$ and $M$, then $|f(b) - f(a)| \le M\,|b - a|$. Nobody has to know more about the slopes than a bound, and nobody has to find the moment.

What did we use? That the spans close on *something*. If only the fractions were points, they could close on a hole. [What a car could do on such a road](/read/dev.ana.deriv.sign.under-your-feet) is hard to believe.

And we used a slope at every point between $a$ and $b$. Where one is missing, cut. If $f$ is continuous, the bound holds on both sides of the cut, and so for both together. So a needle that jumps once, like that of the second car, is no excuse. But there is a limit to this. There is a continuous function that is constant on each of infinitely many pieces of the way from $0$ to $1$. [Together they have the length $1$][^stairs], and still it climbs from $0$ to $1$.

[^stairs]: [The staircase of Cantor](/atom/ana.lebesgue.false-staircase.witness). It climbs at points that form a dust of the length $0$, and there are more of them than one could count.

## Exactly 150

"Too fast, then," says the driver. "But my needle was never at exactly $150$."

:::write guess line
Must the needle have stood at exactly $150$ at some moment? Say yes or no, and why you think so, in one line.
:::

The hunt does not decide this. It leads to a moment of high speed, and if one keeps the slower halves, to a moment of low speed. Nobody has said that the needle takes all speeds in between.

So let a *steady car* pass the first camera beside the first one, and drive at $150$ all the time. It is beside the first car again at the second camera. In between, one of them may be ahead. By how much the first car is ahead we call its *lead*. It is negative if the first car is behind, and at both cameras it is $0$.

::live ana-deriv/lead

:::pause
Suppose that the lead is greatest at some moment between the cameras. Which of the two cars is faster at this moment?
+++
Neither. If the first car were faster, its lead would still be growing, and a moment later it would be greater. If it were slower, the lead would have been greater a moment before.
:::

Say it with slopes. Let $f$ be greatest at a point $x$ between $a$ and $b$, and have a slope there. No step leads higher. For $h > 0$ the average slope $\frac{f(x + h) - f(x)}h$ is not positive, so its limit is not positive either. For $h < 0$ it is not negative, and neither is its limit. So the slope is $0$. In the same way it is $0$ at a lowest point between $a$ and $b$. *At the top there is no up and no down.*

Is there a greatest lead at all? A continuous function on a closed interval [has a highest and a lowest point][^top]. If the lead is ever positive, the highest point lies between the cameras. If it is ever negative, the lowest point does. If it is neither, the two cars drive side by side all the time, and the slope is $0$ everywhere.

[^top]: That is, a point with the largest value, and one with the least. [Why there is one](/read/dev.ana.cont.extreme.fastest-kilometre), and what the ends of the interval have to do with it. Again the line must not have gaps.

:::atom ana.deriv.rolle | Who comes back was level
Let $a < b$, let $f$ be continuous for $a \le x \le b$, with a slope at every point between $a$ and $b$, and let $f(a) = f(b)$. Then there is a point between $a$ and $b$ at which the slope is $0$.
:::

This is *Rolle's theorem*, and we have just proved it: with $f(a)$ in place of $0$ nothing changes. Now use it for the lead. Let $m$ be the average from $a$ to $b$. The [lead][^ahead] is $f(x) - f(a) - m\,(x - a)$. Its slope is $f'(x) - m$, for the error of $f$ is the error of the lead as well. At some moment it is $0$.

[^ahead]: ![ahead]
  Above, the two cars. Below, the lead. Where it is greatest, the first car is as fast as the steady one.

:::atom ana.deriv.mean-value | The mean value theorem
Let $a < b$, and let $f$ be continuous for $a \le x \le b$, with a slope at every point between $a$ and $b$. Then there is a point $t$ between $a$ and $b$ with

$$f'(t) = \frac{f(b) - f(a)}{b - a} .$$
:::

*If there is a slope everywhere on the way, the average slope is one of these slopes.*

:::recall guess
Yes, if the car has a speed at every moment between the cameras. If you let the needle jump over $150$, you have found what is needed to avoid it: a moment without a speed. The car that went from $120$ to $165$ has such a moment, and it was never at $150$.
:::

We have not asked that the speed is continuous. [It skips no value all the same](/read/dev.ana.deriv.sign.under-your-feet), and this is another theorem.

**Only the moment is missing.** Suppose once more that only the fractions are points. Let $f(x) = x^3 - x$. Two different points $a$ and $b$ have the same value exactly if $a^2 + ab + b^2 = 1$. The fractions $\frac37$ and $\frac57$ do this, because $9 + 15 + 25 = 49$. So do [$\frac7{13}$ and $\frac8{13}$][^level], and $\frac{104}{181}$ and $\frac{105}{181}$. Each of these spans lies in the one before, and on each the average slope is $0$. But the slope $3x^2 - 1$ is $0$ [at no fraction][^three]. There are such spans as short as you like, as one of the problems below shows. Every span is there, and only the moment is missing.

[^level]: ![level]
  The bottom of the curve, with the first two spans. The third is too short to be drawn. The ring is at $\frac1{\sqrt3}$.

[^three]: Let $3p^2 = q^2$ with whole numbers $p, q \ge 1$. On the right the prime factor $3$ occurs an even number of times, and on the left an odd number of times.

**Two things that change.** Put any other car in place of the steady one. If it passes both cameras together with the first, the lead is still $0$ at both, and at some moment the two speeds are equal. What if the two do not even go the same way?

:::write walkers proof | A walk in the plane
A walker goes from $A$ to $B$ in the plane, from the time $a$ to the time $b$. At the time $t$ they are at the point $(g(t), f(t))$. Both functions are continuous, and have slopes at every moment between $a$ and $b$. So the velocity is the pair $(g'(t), f'(t))$.

Let $A \ne B$. Show that at some moment the velocity is parallel to the straight way from $A$ to $B$, or zero.

And if the walker goes round a lake and comes back, so that $A = B$? Must there be a moment at which the velocity is the average velocity?
+++
One would like to use the mean value theorem for $f$ and for $g$. This gives two moments, one for each, and they need not be the same. So look for *one* function. What plays the part of the lead? The distance from the straight line through $A$ and $B$, positive on one side and negative on the other. Up to a fixed factor it is
$$\begin{aligned}L(t) = {}&\bigl(f(b) - f(a)\bigr)\bigl(g(t) - g(a)\bigr) \\ &- \bigl(g(b) - g(a)\bigr)\bigl(f(t) - f(a)\bigr) .\end{aligned}$$
This is $0$ for $t = a$ and for $t = b$. So at some $t$ between them its slope is $0$, that is, $(f(b) - f(a))\,g'(t) = (g(b) - g(a))\,f'(t)$. As $A \ne B$, this says that $(g'(t), f'(t))$ is a multiple of $(g(b) - g(a), f(b) - f(a))$, perhaps the multiple by $0$.

Round the lake the average velocity is zero. And no, there need not be such a moment. Whoever walks round a circular lake with a constant speed that is not zero never stands still.
:::

If $A \ne B$, then at a moment between $a$ and $b$ at which the walker is [farthest from the straight line][^walk] through $A$ and $B$, they walk parallel to it or stand still. In numbers, and also for $A = B$, this is the mean value theorem for two functions:

> **Two functions, one moment.** Let $a < b$, and let $f$ and $g$ be continuous for $a \le x \le b$, with slopes at every point between $a$ and $b$. Then there is a point $t$ between $a$ and $b$ with
>
> $$\bigl(f(b) - f(a)\bigr)\,g'(t) = \bigl(g(b) - g(a)\bigr)\,f'(t) .$$

[^walk]: ![walk]
  At the place that is farthest from the line, the walker goes in the direction from $A$ to $B$, or stands still, or goes back.

For the difference between the two sides, with $t$ free, is the slope of

$$\begin{aligned}L(t) = {}&\bigl(f(b) - f(a)\bigr)\bigl(g(t) - g(a)\bigr) \\ &- \bigl(g(b) - g(a)\bigr)\bigl(f(t) - f(a)\bigr) ,\end{aligned}$$

and $L$ is $0$ at both ends. With $g(x) = x$ it is the theorem from before. It is [named after Cauchy](/atom/ana.deriv.mean-value). If one goes round a lake, it only says that $0 = 0$: in the plane an average velocity need not be the velocity at any moment.

::drills road

**The fine, twice.** The mean value theorem gives back the first theorem in one line: the average is a slope somewhere, so it is not larger than $M$. Did we need the hunt, then?

::proofs two-ways

The top finds the average exactly, and it says where to look: where the lead is greatest or least. For this it needs a *greatest* and a *least*. The hunt finds only some moment at which the bound is broken. But in place of a top it uses that two halves cannot both fall short of the whole, and this is true even where nothing is highest. If a walker in the plane gets $d$ away from the start, then in one of the two halves of the time they got at least $\frac d2$ away from where they were. So round the lake, as everywhere in the plane, [a bound for the speed remains a bound for the way](/read/dev.ana.deriv.sign.under-your-feet).

## From the needle to the road

So far the road has told us something about the needle. It is at least as useful the other way round. Whoever has a bound for all the slopes knows how far a value can move.

For example, which $x > 0$ has $x^5 + x = 35$? For $x = 2$ the left side is $34$, and for $x = 3$ it is $246$. It [skips no value](/read/dev.ana.cont.universal-chord.kilometre-nobody-ran) in between, so there is a solution, and it should be a little larger than $2$. But how much? One could try one number after the other. Slopes can say it without trying, if one knows them at *all* points of an interval. But nobody takes infinitely many limits one after the other. We need rules.

We find them as we found everything here: *say what is exactly true for a span, and then let the span close.* Let $f$ and $g$ have slopes at $x$. Take a span with the ends $x$ and $x + h$, and write $\Delta f = f(x + h) - f(x)$ for the change of $f$ over it.

**Sums.** $\Delta(f + g) = \Delta f + \Delta g$. Divided by $h$ this stays true, and it stays true in the limit. So $(f + g)' = f' + g'$. In the same way $(cf)' = c\,f'$ for every number $c$.

**Products.** Draw $fg$ as a rectangle with the sides $f$ and $g$. What is added are [two strips][^growth], and no error is left:

$$\Delta(fg) = f(x + h)\,\Delta g + g(x)\,\Delta f .$$

Divide by $h$, and let $h$ go to $0$. As $f$ is continuous at $x$, $f(x + h)$ goes to $f(x)$. So $(fg)' = f\,g' + g\,f'$.

[^growth]: ![growth]
  The change from $x$ to $x + h$, drawn for positive sides that grow. The equation holds for all numbers: multiply out. The strip above is $f(x + h)$ long, and the strip on the right is $g(x)$ high. If one cuts out the corner between them, its area is $\Delta f \cdot \Delta g$, which is small compared with $h$. In [Newton's method](/read/dev.ana.deriv.newton.what-was-dropped) such a corner is what is dropped.

A constant has the slope $0$, and the function $x$ has the slope $1$. So $x \cdot x$ has the slope $x + x = 2x$, and $x \cdot x^2$ has $2x^2 + x^2 = 3x^2$. If $x^n$ has the slope $nx^{n - 1}$, then $x \cdot x^n$ has $n x^n + x^n = (n + 1)x^n$. So $x^n$ has the slope $nx^{n - 1}$ for every $n = 1, 2, 3, \dots$, and with sums and multiples we get the slope of every polynomial.

**One after the other.** Now put $g(x)$ into $f$. First $g$ makes from the step $h$ the step $k = \Delta g$. Then $f$ makes from $k$ the change of $f(g(x))$. For a span this is exact:

$$\begin{aligned}&\frac{f(g(x + h)) - f(g(x))}h \\ &\qquad = \frac{f(g(x) + k) - f(g(x))}k \cdot \frac kh .\end{aligned}$$

Let the span close. Then the last factor goes to $g'(x)$. The one before it goes to the slope of $f$, taken at the point $g(x)$. This is what one expects. A slope is the factor by which a short step is multiplied, up to an error that is small compared with the step. *One after the other, the factors multiply.* So it stands in many books. But one divides here by $k$. If $g$ is constant near $x$, this is never allowed, but then the change of $f(g(x))$ is $0$ as well, and the rule is right. For every other $g$ one might rely on this:

:::atom ana.deriv.false-no-return | Does a function leave its value at once?
If $g$ has a slope at $x$ and is not constant on any interval around $x$, then $g(x + h) \ne g(x)$ for all $h \ne 0$ that are close enough to $0$.
:::

:::pause
This is false. You have met a function that shows it. Which one, and at which point?
+++
The function with $g(0) = 0$ and $g(h) = h^2\sin\frac\pi h$ has the slope $0$ at $0$. And $g\left(\frac1n\right) = 0$ for $n = 1, 2, 3, \dots$ It comes back to its value again and again, as close to $0$ as you like.
:::

The swinging function comes back to its value at $0$ again and again. So $k$ may be $0$ for steps $h$ as small as you like, and then the product has no meaning. The cure is not to divide by $k$. Write $y = g(x)$. That $f$ has a slope at $y$ means

$$f(y + k) - f(y) = f'(y)\,k + r(k) ,$$

and this is also right for $k = 0$, if we put $r(0) = 0$. Now divide by $h$, which is never $0$. The first part, $f'(y)\,\frac kh$, goes to $f'(y)\,g'(x)$. And the second goes to $0$: if $h$ goes to $0$, so does $k$, and from some point on $|r(k)| \le \varepsilon|k|$. So $\left|\frac{r(k)}h\right|$ is at most $\varepsilon\left|\frac kh\right|$. Here $\frac kh$ has a limit, and $\varepsilon$ was as small as we liked.

:::atom ana.deriv.chain | The product and the chain
If $f$ and $g$ have slopes at $x$, then $fg$ has one, and $(fg)' = f'g + fg'$ there. If $g$ has a slope at $x$, and $f$, defined on an interval that contains all values of $g$, has a slope at $g(x)$, then $f(g(x))$ has the slope $f'(g(x)) \cdot g'(x)$.
:::

The second is called the *chain rule*. With the slope of $\frac1x$ it says that $\frac1g$ has the slope $-\frac{g'}{g^2}$, if $g$ is nowhere $0$. With the product rule this gives the quotients:

$$\left(\frac fg\right)' = \frac{f'g - fg'}{g^2} .$$

**The way back.** Let $f$ take no value twice. Its *inverse* $f^{-1}$ leads from the value $f(x)$ back to $x$. Its graph is the same graph with [the two directions exchanged][^mirror]. If $f$ makes the step $k$ from the step $h$, then $f^{-1}$ makes $h$ from $k$. For a span this is exact: the average slope of the inverse is $\frac hk = 1 \big/ \frac kh$. Now let $k$ go to $0$. If $f$ is continuous on an interval, [so is its inverse][^inverse], and $h$ goes to $0$ as well. So $\frac kh$ goes to $f'(x)$, and if this is not $0$, then $\frac hk$ goes to $\frac1{f'(x)}$.

[^mirror]: ![mirror]
  Left, a function, and right, its inverse. The same two steps, in exchanged places.

[^inverse]: [When can a function be undone?](/read/dev.ana.cont.injective-monotone.first-arrivals)

:::atom ana.deriv.inverse | The slope of the inverse
Let $f$ be continuous for $a \le x \le b$ and take no value twice. Let $x$ be a point between $a$ and $b$ where $f$ has a slope that is not $0$. Then $f^{-1}$ has a slope at $f(x)$, and it is $\frac1{f'(x)}$.
:::

For example, for $x > 0$ the square has the slope $2x$ at $x$. So the root has the slope $\frac1{2x}$ at $x^2$, that is, $\frac1{2\sqrt y}$ at $y$. And where the slope is $0$? The function $x^3$ is level at $0$. There its inverse, the cube root, has the average slopes $\frac{\sqrt[3]k}k$, and these grow beyond every bound. The inverse has no slope at $0$.

::drills rules

**Without solving it.** Back to $x^5 + x = 35$. For $x \ge 0$ the function $f(x) = x^5 + x$ grows with $x$, so it takes no value twice. Let $q$ be its inverse. We know $q(34) = 2$, and we want $q(35)$. At $y = x^5 + x$ the inverse has the slope $\frac1{5x^4 + 1}$, if $x > 0$.

:::pause
For $y \ge 34$ we have $x \ge 2$. What does this say about $q(35)$? And what do you then know about the slopes between $34$ and $35$?
+++
The slopes are at most $\frac1{5 \cdot 16 + 1} = \frac1{81}$. So $q(35) \le 2 + \frac1{81}$, and this is less than $2.0124$. So between $34$ and $35$ the $x$ are less than $2.0124$. Then $5x^4 + 1$ is less than $83.01$, and the slopes are larger than $\frac1{83.01}$.
:::

So all the slopes between $34$ and $35$ lie between $\frac1{83.01}$ and $\frac1{81}$, and

$$2 + \frac1{83.01} \le q(35) \le 2 + \frac1{81} .$$

So the solution lies between $2.01204$ and $2.01235$. It begins with $2.012$, and nobody has solved the equation.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If one halves a span, one of the halves has an average that is at least that of the whole. So an excess can be followed into a single moment, and if $f$ has a slope there, the excess is in the slope.
- The slope of a function at a point is the number $c$ for which $f(x) + c\,h$ differs from $f(x + h)$ only by something small compared with $h$. The averages of short spans that contain the point go to it.
- If a function is continuous on a closed interval, has a slope at every point inside, and none of them is larger than $M$, then it grows at most by $M$ times the length.
- At a highest or lowest point inside an interval the slope is $0$, if there is a slope. To find a moment with the average slope, subtract the straight line with the same two ends, and go to a highest or a lowest point that lies inside.
- Rules for slopes: say what is exactly true for a span, then let the span close. Do not divide by a step that may be $0$.
:::

## Problems

:::write means proof | Which moment?
Let $0 < a < b$. The mean value theorem gives a point between $a$ and $b$. Which point is it for $x^2$, for $\frac1x$, for $x^3$ and for $\sqrt x$? Show for the first two, without the theorem, that it lies between $a$ and $b$. In which order do the four points stand for $a = 1$ and $b = 4$?
+++
For $x^2$: $\frac{b^2 - a^2}{b - a} = a + b = 2x$, so $x = \frac{a + b}2$, always the middle. For $\frac1x$: $\frac1b - \frac1a = -\frac{b - a}{ab}$, so $-\frac1{ab} = -\frac1{x^2}$ and $x = \sqrt{ab}$. They lie between $a$ and $b$, since $2a < a + b < 2b$ and $a^2 < ab < b^2$.

For $x^3$: $a^2 + ab + b^2 = 3x^2$, so $x = \sqrt{\frac{a^2 + ab + b^2}3}$. For $\sqrt x$: $\frac{\sqrt b - \sqrt a}{b - a} = \frac1{\sqrt a + \sqrt b} = \frac1{2\sqrt x}$, so $x = \left(\frac{\sqrt a + \sqrt b}2\right)^2$.

For $1$ and $4$ we get $2$ from $\frac1x$, then $2.25$ from $\sqrt x$, $2.5$ from $x^2$, and $\sqrt7 = 2.64\dots$ from $x^3$. In each case there is only one such point. So each function gives a *mean* of $a$ and $b$. Those of $x^2$ and $\frac1x$ are the arithmetic and the geometric mean.
:::

:::write promised short | Promised, or there by luck
Here are four functions, each with an interval. For which of them does the mean value theorem promise a point inside at which the slope is the average slope? And for which is there such a point? (You may use that the sine has a slope everywhere.)

1. $\sqrt x$ from $0$ to $1$
2. $\sqrt[3]x$ from $-1$ to $1$
3. $\sqrt[3]{x^2}$ from $-1$ to $1$
4. $x^2\sin\frac\pi x$, with the value $0$ at $0$, from $0$ to $1$
+++
1. Promised. At $0$ the root has no slope, but the theorem asks for none at the ends. The average is $1$, and $\frac1{2\sqrt x} = 1$ for $x = \frac14$.
2. Not promised, since there is no slope at $0$. But there are two such points. The average is $1$. For $x \ne 0$ the slope is $\frac1{3(\sqrt[3]x)^2}$, and this is $1$ for $x = \pm\frac1{3\sqrt3}$.
3. Not promised, for the same reason, and here there is none. The average is $0$. By the chain rule the slope at $x \ne 0$ is $2\sqrt[3]x \cdot \frac1{3(\sqrt[3]x)^2} = \frac2{3\sqrt[3]x}$, and this is never $0$.
4. Promised. The function is continuous, and between $0$ and $1$ it has a slope everywhere. The average is $0$. There are even infinitely many such points, one between any two neighbours of $1, \frac12, \frac13, \dots$, since the function is $0$ there.

If a condition fails, the theorem does not say that the point is missing. It says nothing.
:::

:::write close-fractions proof | As short as you like
Let $f(x) = x^3 - x$. We have met the fractions $\frac{104}{181}$ and $\frac{105}{181}$, which have the same value. Show that there are two different fractions with the same value whose distance is as small as one likes.
+++
One could try to go on with the pattern $\frac pn$ and $\frac{p + 1}n$. This leads to the equation $n^2 = 3p^2 + 3p + 1$, whose solutions are not easy to see. But we know one solution of $a^2 + ab + b^2 = 1$ without any work, $a = 1$ and $b = 0$. Draw straight lines with fractions as slopes through this point, and see where else they meet the curve.

So put $a = 1 - ut$ and $b = t$. Then $a^2 + ab + b^2 - 1 = t\,\bigl(t\,(u^2 - u + 1) - (2u - 1)\bigr)$. Besides $t = 0$ this is $0$ for
$$\begin{aligned}b &= t = \frac{2u - 1}{u^2 - u + 1} , \\ a &= 1 - ut = \frac{1 - u^2}{u^2 - u + 1} .\end{aligned}$$
(The denominator is $\left(u - \frac12\right)^2 + \frac34$, so it is never $0$.) For every fraction $u$ these are two fractions, and if they are different, they have the same value. Their difference is
$$a - b = \frac{2 - 2u - u^2}{u^2 - u + 1} = \frac{3 - (u + 1)^2}{u^2 - u + 1} .$$
It is $0$ only for $(u + 1)^2 = 3$, and so for no fraction. Now the denominator is at least $\frac34$. So take fractions $u$ for which $(u + 1)^2$ is as close to $3$ as one likes. There are such fractions, since there are fractions as close to $\sqrt3$ as one likes. Then $a - b$ is as small as one likes, and never $0$.

For $u = \frac23$ one gets $\frac57$ and $\frac37$, and for $u = \frac34$ one gets $\frac7{13}$ and $\frac8{13}$.
:::

:::write meetings proof | How often do they meet?
Let $p$ be a polynomial of degree at most $n$, with real coefficients. How many real solutions can $e^x = p(x)$ have at most? Is the bound reached for every $n$? (All you need to know about $e^x$ is that it is its own slope and never $0$.)
+++
Try small cases first. For $n = 0$ one meets a level line, at most once. For $n = 1$ it is a straight line. If it met the curve three times, then $e^x - p(x)$ would be $0$ three times, its slope twice, and the slope of its slope once. But this is $e^x$.

So in general there are at most $n + 1$ solutions. Let $f(x) = e^x - p(x)$. If $f$ has $m + 1$ different zeros, then between each two neighbours there is a zero of $f'$, so $f'$ has at least $m$. If $f$ had $n + 2$ zeros, then the slope taken $n + 1$ times would have at least one. But this is $e^x$, because nothing is left of $p$.

The bound is reached. $e^x = 1$ has $1$ solution and $e^x = 1 + 2x$ has $2$. And for every $n$ there is a polynomial of degree at most $n$ through $n + 1$ points of the graph of $e^x$. Let $x_0, \dots, x_n$ be the places of these points. For each of them take the product of the $n$ factors $x - c$, where $c$ runs through the others. Among $x_0, \dots, x_n$ it is $0$ at all but this one. So a sum of multiples of these products has the right value at each of them.
:::

:::write from-rest proof | From rest to rest
A car stands at a traffic light. Ten kilometres farther and four minutes later it stands at the next one. It had a speed at every moment, also at the first and at the last, and there the speed was $0$. What is the smallest number of moments at which its needle can have stood at exactly $150$?
+++
The mean value theorem gives one moment. It does not use that the car stands at both ends, and this should be worth something. One may think that the needle has to come up through $150$ and go down again. This is a good guess, but it uses that a speed skips no value. The lead gives both moments at once.

Let $L$ be the lead over a car that drives at a steady $150$ all the time. At both ends $L$ is $0$, and there its slope is $-150$, because the needle is at $0$. So just after the start $L$ is negative. Just before the end $L$ is positive, for with a negative slope it must come down to $0$.

So the lowest value of $L$ is negative. It is taken between the ends, and there the slope of $L$ is $0$. The highest value is positive, and it is also taken between the ends, with the slope $0$. The two moments are different, because the values are. So the needle stood at $150$ at least twice.

Twice is possible. Let the speed after the part $s$ of the time be $150 \cdot 6s(1 - s)$, with $0 \le s \le 1$. This is the slope of a way that leads from $0$ to $10$ kilometres, $10\,(3s^2 - 2s^3)$. The needle is at $150$ if $6s(1 - s) = 1$, and this has exactly two solutions, both between $0$ and $1$.
:::
