title: Again and again
question: When does repeating a step lead to a solution?
design: contraction
needs: derivative, integral, a sequence whose places crowd together has a limit, the mean value theorem by name
colour: #b32d17
form: chapters

# Press it again
@ Where does a walk go?

Take a calculator, set it to radians, type any number, and press the key $\cos$. Press it again. And again. After some twenty presses the first digits stop changing, and after about sixty, if the calculator keeps enough digits, the first ten stand still:
$$0.7390851332$$
Whoever begins with another number gets the same ten digits. Nobody asked the calculator a question, and it has given an answer. What was the question?

:::piece bench
:::

*Try all the steps, from different starting places.* In the picture, the walk goes up or down to the curve, then across to the diagonal, and again to the curve. Where the curve meets the diagonal, the step changes nothing.

:::try observe
Sort what you have seen. Which walks settle? Which run away? Which do neither? Can you see from the curve alone what will happen?
+++ A hint
Look at how steep the curve is at the place where it meets the diagonal.
+++ Ours
- "Halve and add $1$" settles at $2$, and $\cos$ settles at $0.739\dots$, with the walk circling round it. $\frac1{1+x^2}$ settles in the same way.
- "Double and subtract $2$" runs away, unless one begins at $2$ exactly.
- $1 - x^3$ meets the diagonal at $0.682\dots$, but the walk from $0.7$ moves away from this place, and in the end it jumps between numbers near $0$ and $1$.
- $\frac12\left(x + \frac2x\right)$ settles very quickly, and $x + \frac1x$ does not settle, although its steps become ever shorter.
- $\sin$ creeps towards $0$, so slowly that one may doubt whether it arrives. It does. The proof, and how slowly it goes, will come when we know more.

It seems that a curve that is flat where it meets the diagonal draws the walk in, and a steep one pushes it away. That is a guess, and a good one. But it speaks of a place that we usually do not know.
:::

## What the calculator was asked

:::law Where a walk can settle
Let $T$ be continuous, and let $x_{n+1} = T(x_n)$. If the walk $x_0, x_1, x_2, \dots$ converges to a point $p$ where $T$ is defined, then $T(p) = p$.
:::

*Proof.* As $x_n \to p$ and $T$ is continuous, $T(x_n) \to T(p)$. But $T(x_n)$ is $x_{n+1}$, and this is the same walk without its first place. So it also tends to $p$. A sequence has only one limit, so $T(p) = p$. $\square$

So the calculator was asked to solve the equation $\cos x = x$. In general, *if* a walk settles, it settles on a solution of $T(x) = x$. Such a solution is called a *fixed point* of $T$. We need no formula for the fixed point of the cosine. The walk gives as many digits as one likes.

Everything hangs on the word "if".

:::answer 0
A first answer, however rough. **When does repeating a step lead to a solution?**
:::

## Where is the comet?

Here is an equation that somebody really has to solve. It will be with us to the end.

A comet moves round the sun in an ellipse. It is fast near the sun and slow far away. Johannes Kepler found how the time and the place are related. Measure time by a number $M$ that grows evenly and gains $2\pi$ in each turn. Describe the place by an angle $E$. Both are $0$ when the comet is nearest to the sun. (On a circle all places are equally near. There one chooses a place to begin, and points the first axis towards it.) Then
$$M = E - e \sin E .$$
Here $e$ says how long and thin the ellipse is. It is $0$ for a circle, and always less than $1$. For Mars it is about $0.093$, and for Halley's comet about $0.967$. When one knows $E$, one knows the place: with the sun at the origin, the first axis pointing to the place nearest to the sun, and half of the long axis as the unit, it is $\left(\cos E - e,\ \sqrt{1 - e^2}\,\sin E\right)$.

So from the place one gets the time within the turn at once. But one wants the opposite. Tonight it is $M = 1$. *Where is the comet?* One has to solve $1 = E - e \sin E$ for $E$, and it is hard to see how one could get $E$ alone on one side.

:::try kepler
Bring Kepler's equation into the form $E = T(E)$, so that one can walk. What do you expect for Mars, and what for the comet?
+++ Ours
$E = M + e \sin E$. So the step is $T(E) = M + e \sin E$. The curve is a sine wave that is squeezed by the factor $e$. It is nowhere steeper than $e$. For Mars it is nearly flat, and the walk should settle at once. For the comet it can be nearly as steep as the diagonal, and one may have doubts.
:::

:::piece orbit
:::

*Move the time and press "Again".* The hollow point is the present guess. For Mars a few presses are enough for the eye. For the comet try a small $M$, when it is near the sun.

# Two walkers
@ How can one know before one has arrived?

We want to know in advance that a walk will settle. But the slope at the fixed point is of no use for that, as long as we do not know the fixed point. We do not even know that there is one.

:::try twowalkers
Here is the idea that solves it. Instead of *one* walker and the goal, take *two* walkers who start at different places, $x$ and $y$. What would you like to be true of the step $T$? Say it without mentioning the goal.
+++ A hint
Look at "halve and add $1$". How far apart are the two after one step?
+++ Ours
They should come closer to each other. For "halve and add $1$" the distance between them is halved in each step, wherever they are. To see that, one needs to know nothing about $2$.

It is natural to ask for a bit more than "closer". There should be *one* factor $q$ with $0 \le q < 1$, the same for all pairs, with
$$|T(x) - T(y)| \le q\,|x - y| .$$
Is it really necessary to have one factor for all? Keep the doubt. It will turn out to be well founded.
:::

Such a map is called a *contraction*, with the factor $q$. For the distance of two numbers we write $|x - y|$. But look at the proofs that follow, and you will see that they use only three things about distance: that it is $0$ only between a point and itself, that it is the same in both directions, and that a detour is never shorter than the direct way. So we write $d(x, y)$ for the distance, and leave open what $x$ and $y$ are. They need not be numbers. Functions have distances too, and so do pictures.

## Build the proof

Let $T$ be a contraction with the factor $q$, and let $x_0$ be any starting place, $x_{n+1} = T(x_n)$.

:::try one
**At most one.** Show that $T$ cannot have two fixed points.
+++ Ours
Put the two walkers on the fixed points $p$ and $p'$. They do not move, so their distance does not change. But $T$ shrinks it: $d(p, p') = d(Tp, Tp') \le q\, d(p, p')$. As $q < 1$, this is possible only if $d(p, p') = 0$.
:::

:::try steps
**The steps become short.** Let $c = d(x_0, x_1)$ be the length of the first step. How long can the step from $x_n$ to $x_{n+1}$ be?
+++ A hint
Let the second walker be the first one, a step ahead.
+++ Ours
Two walkers start at $x_0$ and at $x_1$. After $n$ steps they are at $x_n$ and $x_{n+1}$, and their distance has been multiplied $n$ times by at most $q$. So $d(x_n, x_{n+1}) \le q^n c$.
:::

:::try rest
**The rest of the way.** How far can the walker still go after the step $n$, in all the steps that remain?
+++ A hint
Add up $q^n c + q^{n+1} c + q^{n+2} c + \cdots$.
+++ Ours
At most $q^n c + q^{n+1}c + \cdots = \frac{q^n c}{1 - q}$. So all later places lie within the distance $\frac{q^n}{1-q}\,c$ of $x_n$. This tends to $0$. The places crowd together.
:::

Now one more thing is needed. If the places of a walk crowd together in this way, there should be a place on which they settle. This is not a property of the walk. It is a property of the world in which one walks. The real numbers have it, and so do the plane and the space. One says that they are *complete*. The fractions do not have it. The step $\frac12\left(x + \frac2x\right)$, starting from $1$, visits only fractions, $1, \frac32, \frac{17}{12}, \frac{577}{408}, \dots$ They crowd together at $\sqrt2$, and there is no such fraction.

:::law The fixed point theorem of Banach
Let $X$ be a complete space with a distance, not empty, and let $T$ be a map from $X$ to itself with $d(Tx, Ty) \le q\, d(x, y)$ for all $x$ and $y$, with one $q$ such that $0 \le q < 1$. Then $T$ has exactly one fixed point $p$. Every walk converges to it, and
$$d(x_n, p) \le \frac{q^n}{1 - q}\, d(x_0, x_1) .$$
:::

*Proof.* By the last three steps there is at most one fixed point, and each walk crowds together. As $X$ is complete, it converges to some $p$. As $d(Tx_n, Tp) \le q\, d(x_n, p)$, the walk $Tx_n$ converges to $Tp$. But it is the same walk without its first place, so $Tp = p$. All later places are within $\frac{q^n}{1-q}\, d(x_0, x_1)$ of $x_n$, and so their limit $p$ is too. $\square$

:::read R:dev.ana.contract.banach.repeating-a-step | When does repeating a step lead to a solution?
The same theorem at a slower pace, with a second proof that does not add up the lengths of the steps. Open it if "complete" or "distance" was too quick for you here.
:::

## The comet is found

Is Kepler's step a contraction? For any two different numbers $a$ and $b$ the mean value theorem gives a place $t$ between them with $\sin a - \sin b = \cos t \cdot (a - b)$, and $|\cos t| \le 1$. So for all $a$ and $b$, also for equal ones,
$$|T(a) - T(b)| = e\,|\sin a - \sin b| \le e\,|a - b| .$$
The factor is $e$, and $e < 1$. *So at each time there is exactly one place for the comet, and the walk finds it from every start.* That there is only one place at a time is something one hopes of a comet. Here it is proved.

And the cosine? On the whole line its curve has the slope $\pm1$ at some places, so there is no factor below $1$ for all pairs. But after one press the number lies between $-1$ and $1$, and it stays there. On this interval the slope of $\cos$ is $-\sin x$, and it is at most $\sin 1 = 0.841\dots$ in size. So on $[-1, 1]$ the cosine is a contraction with the factor $0.842$. Every start leads there in one step.

:::try presses
How many presses are enough for ten correct digits, that is, for an error below $10^{-10}$? Compute it for the cosine, starting from $1$, where the first step is less than $1$ long. Then for Mars and for the comet, starting from $E = M$, where the first step is at most $e$ long.
+++ A hint
Solve $\frac{q^n}{1-q}\,c \le 10^{-10}$ for $n$, with logarithms.
+++ Ours
For the cosine $n \ge \frac{\log\left(10^{-10}(1 - q)\right)}{\log q}$ with $q = 0.8415$. This gives $145$ presses. For Mars $n = 9$ is enough. For the comet the formula asks for $787$.

And how many did it really take? For the cosine only $55$. For the comet at $M = 1$ only $20$, and at $M = 0.1$ it was $64$. The theorem has promised the right thing, and it was far too careful.
:::

Why was it too careful? The factor $q$ has to be good for *all* pairs, also for those far from the goal. For the comet, $e = 0.967$ is needed only where $\cos E$ is near $1$ or $-1$, that is, near the two ends of the long axis. At $M = 1$ the walk ends at $E \approx 1.911$, and there the slope of the step is $e \cos E \approx -0.32$. Near the goal each step cuts the error to about a third.

## Ask the walk itself

There is a better estimate, if one is ready to walk first and ask afterwards.

:::try posterior
You are at $x_n$, and the last step had the length $d(x_{n-1}, x_n)$. Show that
$$d(x_n, p) \le \frac{q}{1 - q}\, d(x_{n-1}, x_n) .$$
+++ A hint
Nothing forbids you to call $x_{n-1}$ the beginning of the walk.
+++ Ours
Apply the estimate of the theorem to the walk that begins at $x_{n-1}$. After one step it is at $x_n$, and $d(x_n, p) \le \frac{q^1}{1-q}\,d(x_{n-1}, x_n)$.
:::

This is what a program uses in order to know when to stop. For the cosine $\frac{q}{1-q}$ is about $5.3$. So when the last step was shorter than $10^{-11}$, the error is below $6 \cdot 10^{-11}$. This speaks of the true length of the step. A display that stands still may hide a change in the digits that it does not show.

It is even more useful than it looks. *It does not matter how you came to $x_{n-1}$.* You may have guessed it, or a friend may have told you. Take any $x$ and make one step. Then the length of this step tells you how far you are from the solution, though you do not know the solution:
$$d(x, p) \le \frac{1}{1 - q}\,d(x, Tx) .$$

## The calculator makes mistakes

A calculator keeps perhaps twelve digits, so as a rule it does not make the step $T$ exactly. It makes the step and a small mistake. Do the mistakes add up?

:::try mistakes
Suppose that instead of $x_{n+1} = T x_n$ one has places $y_n$ with $d(y_{n+1}, T y_n) \le \varepsilon$. How far can $y_n$ be from the fixed point after a long time?
+++ A hint
Let $a_n = d(y_n, p)$. What can you say about $a_{n+1}$?
+++ Ours
$a_{n+1} \le d(y_{n+1}, Ty_n) + d(Ty_n, Tp) \le \varepsilon + q\,a_n$. So $a_1 \le \varepsilon + q a_0$, and $a_2 \le \varepsilon + q\varepsilon + q^2 a_0$, and so on:
$$a_n \le \varepsilon\,(1 + q + q^2 + \cdots) + q^n a_0 \le \frac{\varepsilon}{1 - q} + q^n a_0 .$$
An old mistake is made smaller by each new step, like everything else. A single one fades away. If a new one is made in each step, they can add up, but never to more than $\frac{\varepsilon}{1 - q}$ in the long run.
:::

So a walk by a contraction forgives. If you press a wrong key in the middle, nothing is lost but time, as long as you stay where the step is a contraction. A long calculation of the usual kind is ruined by one slip. This one forgets it.

The same line of thought answers a question about the comet. The clock is never exactly right. If the time $M$ is wrong by $\delta$, how wrong is the place $E$? Let $T$ and $S$ be two steps, both contractions with the factor $q$, with $d(Tx, Sx) \le \delta$ for all $x$. Let $p$ and $s$ be their fixed points. Then $d(p, s) = d(Tp, Ss) \le d(Tp, Ts) + d(Ts, Ss) \le q\,d(p, s) + \delta$, and so
$$d(p, s) \le \frac{\delta}{1 - q} .$$
*A small change of the question changes the answer only a little.* For Mars the factor $\frac1{1-e}$ is about $1.1$. For Halley's comet it is about $30$. It must be so. When the comet passes the sun, it is so fast that a small mistake in the time means a large one in the place. In numbers, $M = E - e\sin E$ grows with the slope $1 - e\cos E$, so $E$ grows with $M$ at the rate $\frac1{1 - e\cos E}$, and at $E = 0$ this is just $\frac1{1-e}$.

:::answer 1
You have a theorem now. **When does repeating a step lead to a solution?** Compare with your first answer. What do you know now that one could not see by pressing keys?
:::

# The step is yours
@ What does one do with a step that does not work?

So far somebody gave us the step. In life one is given an *equation*, and the step has to be made. Let us solve
$$x^3 + x = 1 .$$
There is exactly one solution, because $x^3 + x$ grows from left to right. It lies between $0$ and $1$.

:::try makesteps
Find at least three different steps $T$ whose fixed point is the solution of this equation. Which of them work? Try to predict it before you use the bench on the first page.
+++ A hint
Put one $x$ alone on one side. There are several $x$ to choose from.
+++ Ours
- $x = 1 - x^3$. It is the most natural one, and it does not work.
- $x(x^2 + 1) = 1$, so $x = \frac1{1 + x^2}$. It works.
- $x^3 = 1 - x$, so $x = \sqrt[3]{1 - x}$. It works too, a little more slowly, if one begins near enough to the solution. From $0$ it only jumps between $0$ and $1$.

There are infinitely many others. One can add the same thing on both sides, and divide by whatever is not zero.
:::

The first and the third are related: $\sqrt[3]{1-x}$ undoes $1 - x^3$. They have the same fixed point, for if $T$ does not move $p$, then $T^{-1}$ does not either. And if $T$ pushes everything away from $p$, then $T^{-1}$ draws it in. *When a step fails, try walking backwards.*

## The slope decides

Now we can prove what the calculator let us guess at the beginning.

:::law What the slope says
Let $T$ have a continuous derivative near a fixed point $p$.
1. If $|T'(p)| < 1$, then every walk that begins near enough to $p$ converges to $p$.
2. If $|T'(p)| > 1$, then no walk converges to $p$, except one that hits $p$ exactly.
:::

:::try slope
Prove the first part. You need an interval around $p$ on which $T$ is a contraction, *and* which $T$ does not leave.
+++ A hint
Choose $q$ between $|T'(p)|$ and $1$. As $T'$ is continuous, $|T'| \le q$ on some interval $[p - r, p + r]$. Now use the mean value theorem.
+++ Ours
On $I = [p - r, p + r]$ we have $|T'| \le q$. By the mean value theorem $|Tx - Ty| \le q\,|x - y|$ for all $x \ne y$ in $I$, and for $x = y$ both sides are $0$. With $y = p$ this says $|Tx - p| \le q\,|x - p| \le r$, so $T$ does not leave $I$. So Banach's theorem holds on $I$, and each walk that begins in $I$ converges to the fixed point in $I$, which is $p$.
:::

*Proof of the second part.* Let $q$ be a number between $1$ and $|T'(p)|$. Then $|T'| \ge q$ on some interval $I$ around $p$, and so $|Tx - p| \ge q\,|x - p|$ for $x$ in $I$. If a walk converged to $p$ without ever being at $p$, it would lie in $I$ from some place on. But then its distance from $p$ would grow in each step. $\square$

For $x^3 + x = 1$ the solution is $p = 0.6823\dots$ The slope of $1 - x^3$ is $-3p^2 \approx -1.397$. The slope of $\frac1{1+x^2}$ is about $-0.64$, and the slope of the third step is $-\frac1{3p^2} \approx -0.716$. This is just what one saw.

Now back to the cosine, whose fixed point is $0.7390\dots$ There its slope is about $-0.6736$. So near this place each press multiplies the error by about $0.6736$. The first press from $1$ does not do so yet: it multiplies the error by about $0.76$. But if we take $0.6736$ for all of them, we get a prediction. At the start the error is about $0.261$, and $0.261 \cdot 0.6736^n$ falls below $10^{-10}$ for the first time at $n = 55$. In fact the error is about $1.45 \cdot 10^{-10}$ after $54$ presses and about $0.98 \cdot 10^{-10}$ after $55$.

:::read R:dev.ana.deriv.mean-value.two-cameras | The mean value theorem
It turns a statement about slopes into one about distances. We use it each time a step on the line has to be judged.
:::

## Look for the best step

If the slope decides, then one should *build* a step with a small slope. Write the equation as $f(x) = 0$, here with $f(x) = x^3 + x - 1$. For each number $m \neq 0$ the step
$$T_m(x) = x - \frac{f(x)}m$$
has exactly the zeros of $f$ as fixed points. One corrects $x$ by a part of the error $f(x)$, and $m$ says how careful one is.

:::piece damp
:::

:::try best
Find by trial the $m$ for which the walk needs the fewest presses. Then calculate the slope of $T_m$ at $p$, and explain what you have found.
+++ Ours
$T_m'(p) = 1 - \frac{f'(p)}m$. For positive $m$ this lies between $-1$ and $1$ exactly when $m > \frac{f'(p)}2$. On the slider $m = 2.40$ wins, with six presses. And $f'(p) = 3p^2 + 1$ is about $2.39671$. If $m$ is smaller than half of this, which is about $1.19836$, the solution pushes the walk away. If $m$ is larger than half of it, the solution draws in every walk that begins near enough, but slowly when $m$ is large. *Near the solution the best $m$ is $f'(p)$ itself*, for then the slope is $0$.

For one single start another $m$ can be quicker by luck. With $m = \frac1{1-p}$ the walk from $1$ arrives in one step.
:::

So near the solution the best step of this kind is $x - \frac{f(x)}{f'(p)}$. It is a nice discovery, with one flaw. To know $f'(p)$ one would have to know $p$, and then one would not need a walk.

:::try newton
What would you do?
+++ A hint
You do not know $p$. But at each moment you have a guess for it, and the guess is getting better.
+++ Ours
Take the best guess that you have. At the place $x$ this is $x$ itself. So put $f'(x)$ in the place of $f'(p)$:
$$N(x) = x - \frac{f(x)}{f'(x)} .$$
:::

This is *Newton's method*. One usually meets it with a picture: replace the curve by its tangent, and go to where the tangent is zero. Here it came out of the wish for a flat step. Is it really flat?
$$N'(x) = 1 - \frac{f'(x)^2 - f(x) f''(x)}{f'(x)^2} = \frac{f(x) f''(x)}{f'(x)^2}, \qquad N'(p) = 0,$$
if $f'(p) \neq 0$ and $f$ has a continuous second derivative. By the last theorem the walk converges if it begins near enough. But something better is true. If the slope is $0$, the factor $q$ gets better and better on the way.

:::law Newton's method
Let $f$ have a continuous second derivative near $p$, with $f(p) = 0$ and $f'(p) \ne 0$. Then there is a constant $C$ such that for all $x$ near $p$
$$|N(x) - p| \le C\,|x - p|^2 .$$
:::

*Proof.* For $x = p$ both sides are $0$. For $x \ne p$ [Taylor's formula](A:ana.deriv.taylor) at $x$ says that $0 = f(p) = f(x) + f'(x)(p - x) + \frac12 f''(t)(p - x)^2$ for some $t$ between $x$ and $p$. Divide by $f'(x)$, which is not zero if $x$ is near $p$. This gives $\frac{f(x)}{f'(x)} + p - x = -\frac{f''(t)}{2f'(x)}(p-x)^2$, and so
$$N(x) - p = \frac{f''(t)}{2 f'(x)}\,(x - p)^2 .$$
Near $p$ the fraction is bounded by some $C$. $\square$

If the fraction is about $1$, an error of $0.001$ becomes one of about $0.000001$, and then of $0.000000000001$. In general the size of the fraction stays below a fixed bound $C$. So, compared with doubling, a step loses at most a fixed number of digits, and this matters less and less as the digits become many. If the fraction tends to $0$, as for $f(x) = x + x^3$ at $0$, one gains far more. *Near such a solution, each step gives about twice as many correct digits, or more.* From $x = 1$ the walk for $x^3 + x = 1$ goes
$$1,\quad 0.75,\quad 0.6860,\quad 0.682340,\quad 0.68232780395,\quad 0.682327803828019,$$
and $\frac1{1+x^2}$ would need about eighty steps for this. For the square root of $2$, with $f(x) = x^2 - 2$, Newton's step is $\frac12\left(x + \frac2x\right)$, the quick one on our bench.

:::try exact
For the square root one can see the squaring exactly. Let $x$ be neither $0$ nor $-\sqrt2$. Let $u = \frac{x - \sqrt2}{x + \sqrt2}$, and let $u'$ be the same for $x' = \frac12\left(x + \frac2x\right)$. Show that $u' = u^2$. For which starts does the walk go to $\sqrt2$?
+++ Ours
$x' - \sqrt2 = \frac{x^2 + 2 - 2\sqrt2\,x}{2x} = \frac{(x - \sqrt2)^2}{2x}$, and in the same way $x' + \sqrt2 = \frac{(x + \sqrt2)^2}{2x}$. The quotient is $u^2$.

So after $n$ steps $u_n = u_0^{2^n}$. The walk goes to $\sqrt2$ when $u_n \to 0$, so when $|u_0| < 1$. This says that $x$ is nearer to $\sqrt2$ than to $-\sqrt2$, that is, $x > 0$. For $x < 0$ it goes to $-\sqrt2$, which is itself a fixed point, and from $0$ one cannot take a step.

Behind the mean of $x$ and $\frac2x$ there is hidden the simplest of all steps, squaring.
:::

And the comet? Here $f(E) = E - e\sin E - M$ and $f'(E) = 1 - e\cos E$. Newton's step is
$$E - \frac{E - e\sin E - M}{1 - e\cos E} .$$
For $M = 0.1$, where the simple walk took $64$ steps for ten digits, it takes $4$ if one begins at $E = 1$.

But Newton's method is not kind to everybody. For $f(x) = x^3 - 2x + 2$ begin at $0$. The next place is $1$, and the next is $0$ again. The walk goes to and fro for ever, though there is a zero, near $-1.77$. The theorem has promised something only for those who begin *near enough*. Banach's theorem, where it applies, asks nothing of the start.

:::read R:dev.ana.deriv.newton.what-was-dropped | How does Newton's method find a root?
How near is near enough? There you find a bound that one can compute if one has bounds for the slope and for how fast it changes, and the same walk among numbers where "near" means "divisible by a high power of $7$".
:::

# On the edge
@ What happens when the walkers hardly come closer?

A theorem has been understood when one knows what happens beside it. We asked for one factor $q < 1$ for all pairs. What if every pair comes closer, but without a common factor?

The step $T(x) = x + \frac1x$, for $x \ge 1$, does so. For $x \neq y$
$$Tx - Ty = (x - y)\left(1 - \frac1{xy}\right),$$
and the bracket lies between $0$ and $1$. Yet there is no fixed point, since $\frac1x$ is never $0$. You saw on the bench how the steps become shorter and shorter, and the walk goes beyond every bound all the same. In fact $(Tx)^2 = x^2 + 2 + \frac1{x^2}$, so the square grows by more than $2$ each time, and after $n$ steps one has passed $\sqrt{2n}$.

This walk could escape because there was room for it, out to infinity. What if there is no room?

:::law When there is no room to escape
Let $T$ map a bounded closed interval $I$ to itself, with $|Tx - Ty| < |x - y|$ for all $x \ne y$. Then $T$ has exactly one fixed point, and every walk converges to it.
:::

:::try compact
Prove it. First find a fixed point, but not by walking. Ask which point of $I$ is moved *least*.
+++ A hint
$|x - Tx|$ is a continuous function on a bounded closed interval, so it has a smallest value, at some $p$. What would happen to $p$ and $Tp$ if this value were not $0$?
+++ Another hint
For the walk: its distance from $p$ becomes smaller in each step, or it is $0$. So it has a limit $r$. Some part of the walk converges to a point $y$. How far is $y$ from $p$? And $Ty$?
+++ Ours
*There is one.* Let $|x - Tx|$ be smallest at $p$. If $Tp \neq p$, then $|Tp - T(Tp)| < |p - Tp|$, so $Tp$ is moved by less than $p$. That cannot be. So $Tp = p$. Two fixed points would keep their distance, so there is only one.

*The walk arrives.* The distances $|x_n - p|$ never grow. So they tend to some $r \ge 0$. The walk stays in a bounded closed interval, so a part of it converges to some $y$ in $I$, and $|y - p| = r$. The places one step later converge to $Ty$, and their distances from $p$ tend to $r$ too. So $|Ty - p| = r = |y - p|$. If $y$ were not $p$, then $Ty$ would be strictly nearer to $p$. So $y = p$ and $r = 0$.
:::

So on a bounded closed interval, coming closer is enough. But we have lost something. Look back at the proof: it does not say how long it takes. The theorem of Banach came with an estimate, and this one comes with none.

## The slowest walk

And that is not only a weakness of the proof. Press $\sin$ again and again, instead of $\cos$. The only fixed point is $0$. Between two different numbers in $[-1, 1]$ the sine makes the distance smaller, so by the last theorem every walk goes to $0$. The slope at $0$ is exactly $1$. This is the case on which our theorem about slopes was silent.

From $x = 1$ one gets after $10$ presses $0.46$, after $100$ presses $0.169$, and after $1000$ presses $0.0546$. A hundred times as many presses give about one digit more.

:::try sine
Find out how fast it is. Look at $\frac1{x_n^2}$ instead of $x_n$. By how much does it grow in one step, when $x_n$ is small? Use $\sin x = x - \frac{x^3}6 + \cdots$
+++ A hint
$\sin^2 x = x^2 - \frac{x^4}3 + \cdots$. So what is $\frac1{\sin^2 x} - \frac1{x^2}$ for small $x$?
+++ Ours
$$\frac1{\sin^2x} - \frac1{x^2} = \frac{x^2 - \sin^2 x}{x^2\sin^2x} = \frac{\frac{x^4}3 - \cdots}{x^4 - \cdots} \to \frac13 \quad \text{as } x \to 0 .$$
As $x_n \to 0$, the number $\frac1{x_n^2}$ grows in each step by an amount that tends to $\frac13$. So the average growth over $n$ steps tends to $\frac13$ as well: $\frac1n \cdot \frac1{x_n^2} \to \frac13$. (The starting value $\frac1{x_0^2}$, divided by $n$, does not matter.) So
$$x_n \sqrt n \to \sqrt3, \qquad x_n \approx \sqrt{\tfrac3n} .$$
For $n = 1000$ this is $0.0548$, and we had $0.0546$. The limit does not depend on where one begins, as long as $\sin x_0$ is not $0$. (If $\sin x_0$ is negative, the sign is reversed.)
:::

From $x = 1$ one would have to press $\sin$ more than $10^{20}$ times to come within $10^{-10}$ of $0$. For between $0$ and $1$ we have $\sin x \ge x\left(1 - \frac{x^2}6\right)$, and so $\frac1{\sin^2x} - \frac1{x^2} \le \frac13 \cdot \left(\frac65\right)^2 < \frac12$. Each press adds less than $\frac12$ to $\frac1{x_n^2}$, which must grow from $1$ to $10^{20}$. With the cosine it was $55$. *A factor below $1$ is worth more than any theorem of mere existence.*

## Beyond the edge

What does a walk do if the slope is larger than $1$ in size, and there is no room to escape? Take
$$T(x) = r\,x(1 - x), \qquad 0 \le x \le 1,$$
with a number $r$ between $1$ and $4$. One can think of a population that grows by a factor when it is small and starves when it is large. The place $p = 1 - \frac1r$ is fixed, and the slope there is $2 - r$.

:::piece logistic
:::

:::try twocycle
Up to $r = 3$ the slope at $p$ is at least $-1$. *Move $r$ slowly beyond $3$.* What do you see? Find the two places by calculation: solve $T(T(x)) = x$ and take away the solutions that you know.
+++ A hint
If $a$ and $b$ are the two places, then $b = ra(1-a)$ and $a = rb(1-b)$. Subtract the two equations and divide by $a - b$. Then add them.
+++ Ours
The walk that is drawn no longer settles on one place. For $r$ a little above $3$ one sees it come closer and closer to jumping between two. (For such $r$ the slopes at $p$ and at $0$ are larger than $1$ in size. So a walk can settle on one of these places only if it hits it exactly.)

Subtracting: $b - a = r(a - b)(1 - a - b)$, so $1 - a - b = -\frac1r$ and $a + b = \frac{r+1}r$. Adding: $a + b = r(a + b) - r(a^2 + b^2)$. With $a^2 + b^2 = (a+b)^2 - 2ab$ this gives $ab = \frac{r+1}{r^2}$. So $a$ and $b$ are the zeros of
$$x^2 - \frac{r+1}r\,x + \frac{r+1}{r^2} .$$
There are two different real ones exactly when $\frac{(r+1)^2}{r^2} > \frac{4(r+1)}{r^2}$, that is, when $r + 1 > 4$. *The pair is born at the moment when the fixed point lets go*, at $r = 3$.

Conversely, the two zeros do change places. If $a$ is one of them, then $ra^2 = (r+1)a - \frac{r+1}r$, so $T(a) = ra - ra^2 = \frac{r+1}r - a$, and that is the other one.
:::

If one makes *two* steps at a time, then $a$ and $b$ are fixed points of the double step. So the theorem on slopes applies to it. By the chain rule the slope of the double step at $a$ is $T'(b)\,T'(a) = r^2(1 - 2a)(1 - 2b)$. With the sum and the product from above it is $4 + 2r - r^2$. Its size is less than $1$ for $3 < r < 1 + \sqrt6 = 3.449\dots$ For these $r$ the pair draws in the walks that begin near it. After that it lets go in its turn, and there are four places, and then eight. If one calculates on, the doublings come at $3$, $3.4495$, $3.5441$, $3.5644$, $3.5688$ and $3.5697$, faster and faster, and they seem to end near $3.57$. Beyond this there are $r$ for which the walk need not come to rest or repeat itself. One is $r = 4$. There the step sends $\sin^2\frac{\pi t}2$ to $\sin^2\frac{\pi s}2$ with [$s = 1 - |1 - 2t|$](A:top.dynamics.tent), and if $t$ is irrational, the numbers $t, s, \dots$ never repeat. For after $n$ steps one is at a whole number plus or minus $2^n t$. If two of these were equal at different times, $t$ would be a fraction.

:::try cot
There is a walk of this kind that one can understand completely. Newton's method for $x^2 + 1 = 0$ looks for a zero that does not exist among the real numbers. The step is $\frac12\left(x - \frac1x\right)$. Put $x = \cot\theta$. What does the step do to $\theta$?
+++ Ours
$\frac12\left(\cot\theta - \tan\theta\right) = \frac{\cos^2\theta - \sin^2\theta}{2\sin\theta\cos\theta} = \cot 2\theta$. It *doubles the angle*, for as long as one can take a step. (From $x = 1$, an angle of $45$ degrees, one comes to $0$ and cannot go on.) Take two walkers who start with angles that differ by a millionth of a degree. The difference doubles with each step, for as long as both can go on, and after twenty-seven steps it is about $134$ degrees. (Angles that differ by $180$ degrees belong to the same place. So once the difference is large, it says nothing any more about how far apart the two are.) As long as the ignorance of the angle is small, each step doubles it. The contraction forgets where one began, and this walk magnifies it.

A walk that goes on for ever cannot settle, for if it did, then by the first theorem on where a walk can settle, its limit would solve $x^2 = -1$. (The step is not continuous at $0$. But near $0$ it leads far away, so it cannot settle there either.)
:::

## Two steps at a time

The thought of making several steps at a time also works in our favour. Write $T^m$ for "$T$, done $m$ times".

:::try power
Let $T$ map a complete space to itself. Suppose that $T$ is not a contraction, but $T^m$ is, for some $m$. Show that $T$ has exactly one fixed point, and that every walk with $T$ converges to it.
+++ A hint
$T^m$ has exactly one fixed point $p$. What does $T^m$ do to the point $Tp$?
+++ Ours
$T^m(Tp) = T(T^m p) = Tp$. So $Tp$ is a fixed point of $T^m$ too. There is only one, so $Tp = p$. And a fixed point of $T$ is also one of $T^m$, so $T$ has no other.

A walk with $T$ from $x_0$ consists of $m$ walks with $T^m$, which begin at $x_0, x_1, \dots, x_{m-1}$. Each of them converges to $p$. So the whole walk does.
:::

The cosine on the whole line is an example. It has the slope $1$ in places. But $\cos(\cos x)$ has the slope $\sin(\cos x)\sin x$, and this is never larger in size than $\sin 1$. So two presses together are a contraction, on the whole line.

:::answer 2
**When does repeating a step lead to a solution?** You have now seen walks that settle quickly, slowly and not at all. Which conditions would you put into your answer, and what does each of them buy?
:::

# A step for the future
@ What if the unknown is not a number?

A law of nature seldom says where something is. It says how it changes. The simplest such law: *something grows at a speed equal to its own size*,
$$y'(t) = y(t), \qquad y(0) = 1 .$$
The unknown is not a number here. It is a whole function, the future of $y$. Does the law, together with the present, determine the future? You may know the solution $e^t$. Forget it for a moment. Could there be another one? And what about a law for whose solution we have no formula?

## Make a step

:::try integral
Turn the law into the form $y = T(y)$, so that one can walk among functions. What does $T$ do to a function?
+++ A hint
Integrate both sides from $0$ to $t$.
+++ Ours
$y(t) - y(0) = \int_0^t y(s)\,ds$. So $y$ is a solution exactly when
$$y(t) = 1 + \int_0^t y(s)\,ds .$$
So $T$ takes a function $y$ and makes from it the function $1 + \int_0^t y(s)\,ds$. Conversely, if a continuous $y$ satisfies this, then its derivative is $y(t)$ and its value at $0$ is $1$. So the law *and* the beginning are both in one equation.
:::

:::try iterate
Now walk. Begin with the laziest guess: nothing changes, $y_0(t) = 1$. Calculate $y_1$, $y_2$, $y_3$. What are you being led to?
+++ Ours
$$y_1 = 1 + t, \quad y_2 = 1 + t + \frac{t^2}2, \quad y_3 = 1 + t + \frac{t^2}2 + \frac{t^3}6, \ \dots$$
One is led to $1 + t + \frac{t^2}{2} + \frac{t^3}{6} + \frac{t^4}{24} + \cdots$. This is how one would *discover* the exponential function if one had only the law.
:::

:::piece future
:::

*Try the other laws, and begin with an absurd guess.* The walk does not care.

## How far apart are two futures?

In order to use the theorem we need a distance between functions, and no gaps. Let $X$ be the set of all continuous functions on $[0, b]$, and let
$$d(y, z) = \text{the largest value of } |y(t) - z(t)| \text{ for } 0 \le t \le b .$$
A detour is not shorter than the direct way, because this is so at each single $t$.

:::law There are no gaps
With this distance, the space of continuous functions on $[0, b]$ is complete.
:::

*Proof.* Let $y_1, y_2, \dots$ crowd together. Then at each single $t$ the numbers $y_n(t)$ crowd together, and they have a limit $y(t)$. Given $\varepsilon > 0$, there is an $N$ such that $|y_n(t) - y_m(t)| \le \varepsilon$ for all $n, m \ge N$ and *all* $t$. Let $m$ grow: $|y_n(t) - y(t)| \le \varepsilon$ for all $n \ge N$ and all $t$. So from $N$ on every $y_n$ is near $y$ everywhere at once. If $y$ is continuous, this says that the distance of $y_n$ from $y$ tends to $0$.

It remains to see that $y$ is continuous. For this we use $y_N$ alone. Let $s$ be near $t$. Then $|y(s) - y(t)| \le |y(s) - y_N(s)| + |y_N(s) - y_N(t)| + |y_N(t) - y(t)|$. The first and the last part are at most $\varepsilon$. The middle one is at most $\varepsilon$ if $s$ is near enough to $t$, because $y_N$ is continuous. $\square$

## One future

Now take any law $y'(t) = F(t, y(t))$ with a beginning $y(0) = a$. Here $F$ is continuous and says how fast $y$ changes at the time $t$ when it is at the place $y$. The step is
$$(Ty)(t) = a + \int_0^t F(s, y(s))\,ds .$$

:::try lipschitz
Compare $Ty$ and $Tz$ for two functions $y$ and $z$. What must one know about $F$ so that $T$ brings them closer? For which $b$ does it work?
+++ A hint
$|Ty(t) - Tz(t)| \le \int_0^t |F(s, y(s)) - F(s, z(s))|\,ds$. You want to have $|y(s) - z(s)|$ under the integral.
+++ Ours
It is enough to have a number $L$ with $|F(t, y) - F(t, z)| \le L\,|y - z|$ for all $t$, $y$, $z$. Two things in different places may have different speeds, but only in proportion to how far apart they are. Then
$$|Ty(t) - Tz(t)| \le \int_0^t L\,|y(s) - z(s)|\,ds \le L\,t\,d(y, z) \le Lb\,d(y,z) .$$
So $T$ is a contraction with the factor $Lb$, if $Lb < 1$. For a short time there is exactly one future.
:::

Only for a short time? One could start again at the end of it, with the place that one has reached. But there is a more beautiful way. Do not estimate too early.

:::try volterra
Make several steps before you judge. We had $|Ty(t) - Tz(t)| \le Lt\,D$ with $D = d(y, z)$. Put *this* under the integral, and not $D$. What do you get for $T^2$? For $T^m$?
+++ Ours
$$|T^2y(t) - T^2z(t)| \le \int_0^t L \cdot Ls\,D\,ds = \frac{(Lt)^2}{2}\,D .$$
Once more, and one has $\frac{(Lt)^3}{6}D$, and after $m$ steps
$$|T^my(t) - T^mz(t)| \le \frac{(Lt)^m}{m!}\,D \le \frac{(Lb)^m}{m!}\,D .$$
If $b$ is large, $\frac{(Lb)^m}{m!}$ may grow at first. But the factorial wins in the end. So for *every* $b$ there is an $m$ for which $T^m$ is a contraction.
:::

By the exercise "two steps at a time" this is all that we need.

:::law One future
Let $b > 0$, and let $F(t, y)$ be continuous for $0 \le t \le b$ and all $y$, with $|F(t, y) - F(t, z)| \le L\,|y - z|$ for some $L$. Then for each $a$ there is exactly one function $y$ on $[0, b]$ with $y'(t) = F(t, y(t))$ and $y(0) = a$. The walk $y, Ty, T^2y, \dots$ leads to it from every continuous function.
:::

This is the theorem of Émile Picard and Ernst Lindelöf. The function $y$ may also have several numbers as its values, for example the places and the speeds of several bodies. The proof stays the same, with the length of a vector in place of $|\cdot|$. So the laws of mechanics, wherever such an $L$ exists, fix the future, once all places and speeds are known at one moment.

:::try lipfail
Consider the law $y' = 3y^{2/3}$ with $y(0) = 0$. (Here $y^{2/3}$ means $\left(\sqrt[3]y\right)^2$.) Check that $y = 0$ is a solution, and $y = t^3$ too. Which hypothesis fails? How many futures are there?
+++ Ours
$(t^3)' = 3t^2 = 3(t^3)^{2/3}$, so both are solutions. The law is continuous. But near $0$ there is no $L$: $\frac{3h^{2/3} - 0}{h - 0} = \frac3{\sqrt[3]h}$ is as large as you like for small $h$.

There are infinitely many futures. For each $c \ge 0$ one can stay at $0$ until the time $c$ and then go off with $(t - c)^3$. The law does not say when to leave. And the walk? From $y_0 = 0$ it stays at $0$. From a positive constant it is led to $t^3$. For from $c\,t^a$ the step makes $\frac{3}{a'}c^{2/3}\,t^{a'}$ with $a' = 1 + \frac23a$. The exponents go to $3$, since each step cuts their distance from $3$ to two thirds. The factors go to $1$, since each step cuts their logarithm to two thirds and adds $\log\frac3{a'}$, which tends to $0$. So here it does matter where one begins.
:::

:::read R:dev.ana.contract.picard.one-future | When does a law of change fix the future?
What if $F$ has such an $L$ only near the beginning? Then the future may end after a finite time. That is told there, and also how fast two futures can part.
:::

# Pictures made of themselves
@ Can a picture be the solution of an equation?

:::piece copier
:::

*Draw something on the sheet, whatever you like, and press "Copy".* The machine makes three copies of the sheet at half the size and pastes them on a new sheet. Then it does the same with this sheet, and so on. After eight copies the large shapes look alike, whatever you have drawn, though one sheet may still have less ink on it than another. Do it with a dot, with your name, with a black sheet.

By now you know this behaviour. It does not matter where one begins. So it looks like a contraction, whose points are *pictures*.

:::try whatpoint
What must be said so that this is more than a way of speaking? Go through the theorem and list what is needed.
+++ Ours
One must say what a point is, what the distance between two pictures is, that there are no gaps, and what the step is. Then one has to show that the step brings any two pictures closer by one factor.
:::

**The points.** A picture is the set of its black points. So let the points of our space be the *bounded closed subsets of the plane that are not empty*. ("Closed" means that each limit of points of the set belongs to it.)

**The step.** Let $f_1, f_2, f_3$ be the three maps of the plane that make the copies, each a shrinking by $\frac12$ and a shift. Then
$$T(A) = f_1(A) \cup f_2(A) \cup f_3(A) .$$
This is a picture again. A continuous map sends a bounded closed set to a bounded closed set, and three such sets together are one too.

**The distance.** When are two pictures close to each other?

:::try hausdorff
Suggest a distance between two sets $A$ and $B$. A first idea is the distance between their nearest points. Why is it no good?
+++ A hint
Two pictures should look alike from a few steps away. So each black point of the one should have a black point of the other near it.
+++ Ours
With the first idea two sets that have a single point in common would be at the distance $0$.

Better: let $d(A, B)$ be the smallest number $r$ such that each point of $A$ has a point of $B$ at a distance of at most $r$, *and* each point of $B$ has a point of $A$ at a distance of at most $r$. Both halves are needed, for a single dot in $B$ is near to $B$, but $B$ need not be near to the dot. (There is a smallest such $r$. How far $a$ is from the nearest point of $B$ changes continuously with $a$, so it has a largest value on the bounded closed set $A$, and the same holds the other way round.)

If $d(A, B) = 0$, each point of $A$ is a limit of points of $B$, and as $B$ is closed, it belongs to $B$. In the same way $B$ is contained in $A$. And a detour is not shorter: go from $a$ to a near $b$, and from there to a near $c$.
:::

:::try closer
Let each $f_i$ shrink distances at least by the factor $q$, with $0 \le q < 1$. Show that $d(T(A), T(B)) \le q\,d(A, B)$.
+++ Ours
Let $r = d(A, B)$. A point of $T(A)$ has the form $f_i(a)$. There is a $b$ in $B$ within $r$ of $a$. Then $f_i(b)$ belongs to $T(B)$, and it is within $qr$ of $f_i(a)$. The other half is the same with $A$ and $B$ exchanged.
:::

**No gaps.** This is the only part where one has to work a little. We need it only for our walk $A_0,\ A_1 = T(A_0),\ A_2, \dots$, with $d(A_n, A_{n+1}) \le q^n c$. Let $r_n = \frac{q^n c}{1-q}$ be the bound for the rest of the way. So $d(A_n, A_m) \le r_n$ for all $m \ge n$.

*Proof that it settles.* Let $U_n$ be the union of all $A_m$ with $m \ge n$, together with all limits of its points. The sets $U_1 \supseteq U_2 \supseteq U_3 \supseteq \dots$ are closed and not empty. They are bounded, because every point of $U_n$ is within $r_n$ of a point of $A_n$. For a point of some $A_m$ this is the bound above, and it passes to limits, because $A_n$ is bounded and closed. Let $K$ be what they all have in common. We claim $d(A_n, K) \le r_n$.

Each point of $K$ belongs to $U_n$, so it is within $r_n$ of $A_n$. Conversely, let $x$ be a point of $A_n$. For each $m \ge n$ there is a point $x_m$ in $A_m$ within $r_n$ of $x$. The $x_m$ are bounded, so a part of them converges to some $y$, which is also within $r_n$ of $x$. For each $k$, the $x_m$ with $m \ge k$ lie in $U_k$, so $y$ lies in $U_k$. So $y$ belongs to $K$. In particular $K$ is not empty. It is closed and bounded, so it is a point of our space. And $r_n \to 0$. $\square$

That $K$ is a fixed point, and the only one, now follows as before: $d(T(A_n), T(K)) \le q\,d(A_n, K) \to 0$, so $A_{n+1}$ converges to $T(K)$ and to $K$.

:::law Hutchinson's theorem
Let $f_1, \dots, f_k$ be one or more maps of the plane that shrink all distances at least by a factor $q$, with $0 \le q < 1$. Then there is exactly one bounded closed set $K$, not empty, with
$$K = f_1(K) \cup \dots \cup f_k(K) .$$
From every bounded closed set $A$ that is not empty, the walk $A, T(A), T^2(A), \dots$ converges to $K$.
:::

John Hutchinson published this in 1981. So the picture that the machine arrives at is the solution of an equation. The equation says: *I consist of three copies of myself.* There is only one such picture, and the machine finds it.

## Draw it with one point

There is a cheaper machine. Take a single point $x$. Choose one of the maps $f_1, f_2, f_3$ by chance, and move the point there. Mark it, choose again, and so on. (Press "Dust".)

:::try dust
Why does the dust fall on the picture $K$, though the point began anywhere?
+++ A hint
How far is $f_i(x)$ from $K$, if $x$ is at the distance $s$ from it?
+++ Ours
Let $y$ be a point of $K$ at the distance $s$ from $x$. Then $f_i(y)$ belongs to $f_i(K)$, so to $K$, and it is within $qs$ of $f_i(x)$. *Whichever* map is chosen, the distance from $K$ is multiplied by at most $q$. After ten steps it is at most $\frac1{1024}$ of what it was, for $q = \frac12$. If the point began on the sheet, the eye now sees it on $K$.

Whether the dust comes near *every* point of $K$ depends on the order of the choices. If one takes the same map for ever, the point only runs to one place. But let the choices be independent, and let each map have a positive chance that is the same in every step. Then with probability $1$ the dust comes as near as one likes to every point of $K$.

For $K$ consists of the pieces $f_{a_1}f_{a_2}\cdots f_{a_n}(K)$, one for each row $a_1, \dots, a_n$, and with large $n$ these pieces are as small as one likes. Suppose that the maps $a_n, \dots, a_2, a_1$ are chosen one after another, in this order, when the point is at $x$. If $x$ is at the distance $s$ from $K$, it arrives within $q^ns$ of a point of this piece. And a given row of $n$ choices surely turns up. Cut the choices into blocks of the length $n$. Each block is the given row with the same positive chance, and the blocks are independent, so the chance that none of the first $m$ blocks is this row tends to $0$ as $m$ grows. There are only countably many rows, so with probability $1$ all of them turn up.
:::

## The question backwards

One can also be given a picture $A$, say a fern, and ask for the maps. If one could find a few maps $f_i$ whose picture $K$ is nearly $A$, then one would not have to store the picture, only the maps. But for each choice of maps one would have to run the machine until it settles, and compare.

:::try collage
Is there a way to see how good the maps are *without* running the machine?
+++ A hint
You have proved it already, for any contraction, when you asked how far a walk still has to go.
+++ Ours
$d(x, p) \le \frac1{1-q}\,d(x, Tx)$ says here
$$d(A, K) \le \frac{1}{1 - q}\; d\bigl(A,\ f_1(A) \cup \dots \cup f_k(A)\bigr) .$$
So one has to cover $A$ well with small copies of itself, in both directions: each point of $A$ should be near to a copy, and each point of each copy near to $A$. A copy that lies far off spoils it, even if the others cover $A$ exactly. If the *collage* is close to $A$, then so is $K$. The estimate that told a calculator when to stop now says how to draw a fern.
:::

:::read R:dev.ana.contract.banach.one-proof-many-spaces | How many theorems is one contraction?
Matrices, inverse functions, and roots modulo all powers of a prime: more spaces in which the same proof works.
:::

# Your turn
@ Which step, in which space?

For each of these problems one has to choose a space, a distance and a step. Open the hints late.

## Four problems

:::try inverse
**Dividing without dividing.** A computer chip can add and multiply quickly, but not divide. Let $a > 0$. Show that the step $T(x) = x(2 - ax)$ leads to $\frac1a$, and say for which starting values. How fast is it?
+++ A hint
Look at the error in the form $1 - ax$.
+++ Ours
$1 - aT(x) = 1 - 2ax + a^2x^2 = (1 - ax)^2$. So the error $1 - ax$ is squared in each step. The walk goes to $\frac1a$ exactly when $|1 - ax_0| < 1$, that is, $0 < x_0 < \frac2a$. (For $x_0 = 0$ or $\frac2a$ it goes to $0$, and otherwise it runs away.) And $1 - ax$ is the error of $x$ as a share of $\frac1a$. If this share is $10^{-k}$ in size, the next one is $10^{-2k}$. So, counted in this way, the number of correct digits doubles in each step. For $x \ne 0$ it is Newton's method for $f(x) = \frac1x - a$, and one never has to divide.
:::

:::try matrix
**Many equations at once.** Let $x_1, \dots, x_n$ be unknown numbers with
$$x_i = a_{i1}x_1 + \dots + a_{in}x_n + b_i \qquad (i = 1, \dots, n).$$
Suppose that in each row $|a_{i1}| + \dots + |a_{in}| \le q < 1$. Show that there is exactly one solution, whatever the $b_i$ are.
+++ A hint
The points are $x = (x_1, \dots, x_n)$, and the right side is the step. Which distance fits a condition on rows?
+++ Ours
Let $d(x, y)$ be the largest of the $|x_i - y_i|$. With this distance the space of all $n$-tuples is complete, because each coordinate is. The $i$-th coordinate of $Tx - Ty$ is $a_{i1}(x_1 - y_1) + \dots + a_{in}(x_n - y_n)$, and in size this is at most $(|a_{i1}| + \dots + |a_{in}|)\,d(x, y) \le q\,d(x, y)$. So $T$ is a contraction, and Banach's theorem gives the rest. It also gives a way to compute the solution.

The condition depends on the distance. If the sizes $|a_{ij}|$ add up to at most $q$ in each *column*, one takes $|x_1 - y_1| + \dots + |x_n - y_n|$ in its place.
:::

:::try pages
**Which page is important?** On a network of $n$ pages, a page is important if important pages link to it. That sounds like a circle. Give page $j$ the importance $v_j \ge 0$, with the sum $1$. Each page shares its importance equally among the pages that it links to (let each link to at least one). To this one adds a small basic amount for all:
$$(Tv)_i = 0.85 \cdot \sum_{j \text{ links to } i} \frac{v_j}{\text{number of pages that } j \text{ links to}} + \frac{0.15}n .$$
Show that there is exactly one solution of $v = Tv$, and that one can find it by repeating.
+++ A hint
The condition here is about columns: what page $j$ gives away is, in all, $v_j$ and not more.
+++ Ours
The space is the set of all $v$ with $v_j \ge 0$ and the sum $1$. It is closed, so it is complete, and $T$ maps it to itself: the shares add up to $0.85$, and the basic amounts to $0.15$. As the distance take $d(v, w) = \sum_j |v_j - w_j|$. For $u = v - w$, page $j$ hands out $u_j$ in equal parts, and the sum of the sizes of what arrives is at most $\sum_j |u_j|$. So $d(Tv, Tw) \le 0.85\,d(v, w)$.

The circle, "important is what the important link to", is a definition after all, because the equation has exactly one solution. Google's first ranking of web pages was of this kind. Two lists of shares are never further apart than $2$. So after fifty rounds the distance from the solution is at most $2 \cdot 0.85^{50}$, which is less than $0.001$, however large the network is.
:::

:::try implicit
**A curve without a formula at hand.** The equation $y + \frac12\sin(xy) = x$ is to define $y$ as a function of $x$, for $-1 \le x \le 1$. Show that for each such $x$ there is exactly one $y$, and that $y$ depends continuously on $x$.
+++ A hint
For a fixed $x$ this is Kepler's equation in disguise. For the second part remember how the comet depends on the clock.
+++ Ours
For a fixed $x$ let $T_x(y) = x - \frac12\sin(xy)$. By the mean value theorem $|T_x(y) - T_x(z)| \le \frac12|x|\,|y - z| \le \frac12|y - z|$. So there is exactly one $y = y(x)$.

Now take $x$ and $x'$. We need the distance between $T_x(s)$ and $T_{x'}(s)$ only at $s = y(x')$. It is at most $|x - x'| + \frac12|x - x'|\,|s|$, and $|s| \le |x'| + \frac12 \le \frac32$. So it is at most $\frac74|x - x'|$. As with the comet, $|y(x) - y(x')| \le \frac12|y(x) - y(x')| + \frac74|x - x'|$, and so $|y(x) - y(x')| \le \frac72|x - x'|$. The function is continuous. We did not need a formula for it.
:::

## Still open

**Which start leads where?** For $x^2 - 2$ the answer was simple: the positive numbers go to $\sqrt2$, the negative ones to $-\sqrt2$. With complex numbers it is as simple for every quadratic polynomial with two different zeros: [each start goes to the nearer zero](A:ana.complex-dynamics.newton), if one of them is nearer. For if $a$ is the nearer zero and $b$ the other, a step squares the number $\frac{z - a}{z - b}$, as it did with $\sqrt2$ and $-\sqrt2$. In 1879 Arthur Cayley asked the same for polynomials of degree three, and could not answer it. For $z^3 = 1$ here is what a computer draws. Each colour belongs to one of the three zeros.

:::piece basins
:::

*Press on a place where colours meet, to enlarge it.* Black are the starts whose calculated walk is not within $0.001$ of a zero after $60$ steps at most, and those from which one comes to $0$, where the step is not defined. Take for each zero all starts whose walk converges to it, however long it takes. A place is on the border of such a set if it does not belong to the set, but has points of it as near as one likes. *Each place on the border of one of the three sets is on the border of the other two as well.*

Here is the reason. The step is $N(z) = \frac{2z^3 + 1}{3z^2}$, and for each of the three zeros $\zeta$
$$N(z) - \zeta = (z - \zeta)^2\,\frac{2z + \zeta}{3z^2} .$$
If $z$ is less than $\frac18$ away from $\zeta$, then $|2z + \zeta| < \frac{13}4$ and $|z| > \frac78$, and the new error is at most half of the old one. So a walk that comes so near is caught: it goes to $\zeta$. And a start near one that is caught by $\zeta$ is caught by $\zeta$ as well, since the place after $n$ steps depends continuously on the start as long as the walk has not met $0$. So the three sets are open, and no two of them have a point in common.

Let $a$ be one of the zeros and $w$ a place on the border of its set. Let $v$ be either of the other two zeros. The place $w$ does not belong to the set of $v$, for this set is open and contains no point of the set of $a$. Suppose that some open disc round $w$ contains no point of the set of $v$. Then no walk from this disc comes nearer to $v$ than $\frac18$. Let $z_n$ be the place after $n$ steps, as a function of the start $z$. It is a quotient of two polynomials, $z_n = \frac{P_n(z)}{Q_n(z)}$, without a common zero. So
$$\frac1{z_n - v} = \frac{Q_n(z)}{P_n(z) - v\,Q_n(z)} .$$
The lower side is never $0$ on the disc, for there $z_n$ would be $v$. So these functions have a derivative on the whole disc, also where a walk has met $0$ and $Q_n$ is $0$. And none of their values is larger than $8$ in size. [A part of this list of functions converges](A:ana.conformal.montel) on the disc to a function that again has a derivative. On the points of the set of $a$, which are an open part of the disc, it is $\frac1{a - v}$. [Then it is the same constant everywhere](A:ana.complex.identity) on the disc, also at $w$, and it is not $0$. So the walk from $w$ never meets $0$. For after that the value would be $0$ at every later step, since infinity stays at infinity. And as the values at $w$ come as near to $\frac1{a - v}$ as one likes, the places come as near to $a$ as one likes, and the walk is caught there. But $w$ does not belong to the set of $a$.

So the border is not a line, and it looks like parts of itself. It is a relative of the fern, though made in another way.

**A step that nobody understands.** Take a positive whole number. If it is even, halve it. If it is odd, take three times the number and add $1$. From $6$ one goes to $3, 10, 5, 16, 8, 4, 2, 1$, and then $4, 2, 1$ for ever. Do all numbers lead to $1$? It has been tested for all numbers up to more than $10^{20}$, and nobody can prove it. *Why does nothing that we have help?* You can now say it exactly. With the usual distance the numbers do not come closer to one another. So one would need another distance, one for which the step is a contraction, if one agrees to stay at $1$ after arriving there. Nobody can name one. *On trust:* Czesław Bessaga proved in 1959 that there is such a distance, with a complete space, as soon as there is no other loop than $4, 2, 1$. But that is a part of what we do not know, and even then a number could come nearer to $1$ for ever and not arrive.

:::answer 3
**When does repeating a step lead to a solution?** Answer for the last time. Say what one has to know about the step, what about the space, and what one gets for it.
:::

:::ours
**Our answer.** If a walk settles on a place where the step is defined and continuous, that place is a solution. It is sure to settle if the step brings any two points closer by one common factor below $1$, and if nothing is missing from the space. Then there is exactly one solution, every start leads to it, and the length of the last step says how far one still is. A single mistake on the way is forgotten, and small ones in every step do only limited harm.

One seldom has such a step from the beginning, and one makes it. One can choose another form of the equation, correct with a better slope, make several steps at a time, stay in a smaller part of the space, or measure the distance in another way. With Newton's method, for a function with a continuous second derivative and near a zero where its slope is not $0$, each step gives about twice as many correct digits, or more.

If any two points come closer, but without a common factor, the walk still arrives on a bounded closed interval. How fast, this alone does not say. Where the step does not bring points closer, a walk may jump between several places, or never come to rest.

And a point need not be a number. If it is a function, the theorem says that a law has one future from each beginning, provided that the law is given for the whole time and for all places, that it is continuous, and that the speeds which it gives at two places differ by at most a fixed multiple of the distance. If it is a picture, it says that there is exactly one picture made of these copies of itself.
:::

:::found
- Where a walk can settle, and when it must
- How far one still is, and why a mistake is forgotten
- Kepler's equation, solved for every time
- What the slope at a fixed point decides
- Newton's method, found as the flattest step, and why the number of digits at least roughly doubles
- Walks without a common factor: the theorem for an interval, and the slowness of the sine
- How a fixed point lets go and a pair is born
- When one law and one beginning have one future
- Exactly one picture consists of given smaller copies of itself
:::
