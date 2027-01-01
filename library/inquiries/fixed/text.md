title: A third without a ruler
question: What happens near a point that stays put?
design: fixed
needs: fractions, square roots, derivative, sine and cosine, vectors in the plane, a little about complex numbers
colour: #5b3a8c
form: chapters

# The guess that mends itself
@ Why does a wrong guess become better?

Take a long strip of paper. You want to mark the place at one third of its length, and you have no ruler. So guess: pinch the paper where you think that one third is. The guess will hardly be exact.

Now fold the *right* edge onto your mark and pinch. This halves the piece on the right of the mark. Then fold the *left* edge onto the new mark and pinch again. This halves the piece on the left. You have a new mark near one third. Do the same two folds again from there, and again.

:::piece strip
:::

*Move the first guess as far away as you like. Then fold.*

:::try observe
Begin with a bad guess, at $0.5$ or at $0.1$. What do the marks do? Call the distance from $\frac13$ the *error*, and give it a minus sign if the mark lies too far to the left. How large is it after two folds, compared with before?
+++ Ours
The marks jump between two places, and these come nearer and nearer to $\frac13$ and $\frac23$. From $0.5$ one gets $0.75$, $0.375$, $0.6875$, $0.34375$. The first error was $0.1667$. After two folds it is $0.0417$, after four $0.0104$. After each pair of folds a quarter is left.
:::

A strip of paper has corrected you! And nobody has told it what a third is.

:::try why
Let $x$ be the place of the mark, with the left edge at $0$ and the right one at $1$. Where is it after each of the two folds? Why does each *pair* of folds leave exactly a quarter of the error?
+++ A hint
The right edge comes onto $x$. The crease lies in the middle between the two.
+++ Another hint
Write $x = \frac13 + e$ and follow $e$.
+++ Ours
The fold from the right leads to the middle of $x$ and $1$, that is $\frac{x + 1}2$. The fold from the left leads to the middle of $0$ and the mark, that is, to half of it. Together $x$ goes to $\frac{x + 1}4$.

For $x = \frac13$ we get $\frac14 \cdot \frac43 = \frac13$. This place stays. If $x = \frac13 + e$, then $\frac{x + 1}4 = \frac13 + \frac e4$. *Each fold halves the distance between two marks*: yours, and the mark of somebody who began exactly right. After both folds that person is at $\frac13$ again, and your error is a quarter.
:::

Two folds take $x$ to $\frac{x + 1}4$. The right place is the one that *stays put*: one third goes to one third. Such a place is also called a *fixed point*. All others come nearer to it, because the error is multiplied by $\frac14$.

Can one find other parts of the strip in this way? The two folds are all we have. Let us write $R$ for the fold from the right and $L$ for the fold from the left.

:::try fifth
Which folds, again and again, lead to one fifth?
+++ A hint
Play it backwards. Before the last fold the mark was at a place which a fold carries to $\frac15$. Was this fold an $L$ or an $R$?
+++ Another hint
An $L$ makes half of the number. So before it there was $\frac25$. And before that?
+++ Ours
Backwards: $\frac15$ is half of $\frac25$, and this is half of $\frac45$. The number $\frac45$ is more than one half, so it cannot come from an $L$. It is the middle between $\frac35$ and $1$. And $\frac35$ is the middle between $\frac15$ and $1$. There we are again.

So fold $R, R, L, L$: from $\frac15$ to $\frac35$, $\frac45$, $\frac25$, $\frac15$. After these four folds the error is only a sixteenth of what it was.
:::

:::try seventh
Three folds in a row carry $x$ to $\frac{x + m}8$ with a whole number $m$ from $0$ to $7$. Why? And which places stay put?
+++ Ours
One fold carries $x$ to $\frac x2$ or to $\frac{x + 1}2$, two folds to $\frac x4$, $\frac{x + 1}4$, $\frac{x + 2}4$ or $\frac{x + 3}4$, and three folds to $\frac{x + m}8$, once for each $m$ from $0$ to $7$. From $x = \frac{x + m}8$ we get $x = \frac m7$. So with three folds one finds all sevenths. (For $m = 0$ and $m = 7$ the place is an edge.)
:::

:::try odd
Show that every fraction $\frac pn$ between $0$ and $1$ with an odd $n$ can be found by repeating a suitable row of folds, from any first guess. What goes wrong with $\frac16$?
+++ A hint
Going backwards from $\frac pn$ means to double the number, and to take away $1$ if it has become more than $1$. How many places can be met?
+++ Another hint
Suppose that a place comes back. Must it be the first one, $\frac pn$?
+++ Ours
Backwards we double $p$, and subtract $n$ if the result is larger than $n$. All numbers that we meet lie between $1$ and $n - 1$: twice $p$ is never exactly $n$, because $n$ is odd. There are only finitely many of them, so one comes a second time. And doubling can be undone: an even number came from its half, and an odd number $q$ from $\frac{q + n}2$. These two rules are just the folds $L$ and $R$. So each place has only one place from which it was reached, and the first number that comes a second time is $p$ itself.

So there is a row of $k$ folds that leads from $\frac pn$ to $\frac pn$. Each fold halves the distance of two marks. If the mark was wrong by $e$, it is wrong by $\frac e{2^k}$ after the row. Repeating the row, we come as near as we like.

From $\frac16$ one gets backwards to $\frac13$, then to $\frac23$ and $\frac13$, and never to $\frac16$ again. No row of folds keeps $\frac16$ in its place. But one more fold from the left, after one has found $\frac13$, gives it.
:::

The method is due to the Japanese paper folder Shuzo Fujimoto, who [published books about folding](https://arxiv.org/abs/2403.09277) around 1980.

What if you play the film backwards? Then the mark at $x$ goes to $4x - 1$, as long as it stays on the strip. The place $\frac13$ still stays put. But an error of a millimetre is $4$ millimetres after one round, then $16$, then $64$. *The same point pulls in one direction of time and pushes in the other.* Whoever begins exactly at $\frac13$ sees no difference at all. Only the neighbours know.

:::answer 0
A first answer, however rough. **What happens near a point that stays put?**
:::

:::found
That a point stays put does not yet tell what its neighbours do. Look at the error instead. Two folds multiply it by $\frac14$, and the same two folds backwards by $4$.
:::

# One and one over
@ What if the factor is different at each place?

The two folds together multiply the error by the same number wherever the mark is. Most steps are not so kind. Here is one that needs only a calculator with a key for $\frac1x$: *take one over the number, and add one.*
$$x \;\mapsto\; 1 + \frac1x$$
Begin with $1$, in fractions: $1$, $2$, $\frac32$, $\frac53$, $\frac85$, $\frac{13}8$, $\frac{21}{13}$, $\dots$ Each numerator is the sum of the two before it. These are the Fibonacci numbers.

:::piece ladder
:::

*Choose a beginning, and take the step. The third column is the error, the number minus* $\varphi = 1.6180\dots$*. The last one says by which number the error was multiplied. All are rounded, and* $\approx 0$ *means an error that is too small for this table, but not* $0$*.*

:::try walk
Begin with $1$, with $100$, with $0.01$ and with $-0.62$. Where does it end? And what does the last column do?
+++ Ours
They all end at $1.618\dots$ From $100$ one is at $1.01$ after one step, and the way from $0.01$ goes over $101$. From $-0.62$ the number at first stays near its beginning for a few steps, then it jumps about, and in the end it comes to $1.618\dots$ too.

The last column begins with quite different numbers, large ones among them. But in the end there is always the same number, about $-0.38197$.
:::

:::try rests
Which numbers stay put under this step?
+++ Ours
$x = 1 + \frac1x$ means $x^2 = x + 1$. This has the two solutions
$$\varphi = \frac{1 + \sqrt5}2 = 1.6180\dots \quad\text{and}\quad -\frac1\varphi = \frac{1 - \sqrt5}2 = -0.6180\dots$$
Indeed their sum is $1$ and their product is $-1$. The number $\varphi$ is the *golden ratio*. Its equation can also be read as $\varphi = 1 + \frac1\varphi$, and we shall use this often.
:::

So there are two points that stay put, and the walk seems to know only one of them. Let us look at the error, as with the paper.

:::try factor
By which number is the error $x - \varphi$ multiplied when $x$ goes to $1 + \frac1x$? What does this number become as $x$ comes near to $\varphi$? Do the same for the other point, $-\frac1\varphi$.
+++ A hint
Subtract $\varphi = 1 + \frac1\varphi$.
+++ Ours
$$1 + \frac1x - \varphi = \frac1x - \frac1\varphi = -\frac{1}{\varphi x}\,(x - \varphi)$$
So the factor is $-\frac1{\varphi x}$. It depends on the place. For $x$ near $\varphi$ it is nearly $-\frac1{\varphi^2} \approx -0.38197$. This is the number in the last column.

Let $\psi = -\frac1\varphi$. The same calculation gives the factor $-\frac1{\psi x}$, which is nearly $-\frac1{\psi^2} = -\varphi^2 = -2.618\dots$ for $x$ near $\psi$. The distance to this point is multiplied by about $2.6$ in each step, and the sign of the error changes. So whoever is near this point, but not on it, moves away from it.
:::

The two numbers are the slopes of the function $1 + \frac1x$ at the two points. That is no accident. If $f(p) = p$, then the factor is
$$\frac{f(x) - p}{x - p} = \frac{f(x) - f(p)}{x - p} ,$$
and the limit of this quotient at $p$ is the derivative $f'(p)$. One calls this number the *multiplier* of the fixed point.

But nearly the same factor is not the same factor. Could the small differences add up to something large in the long run?

:::try trap
Let $f(p) = p$ and $|f'(p)| < 1$. Show that every $x$ near enough to $p$ comes in to $p$ under repeated steps.
+++ A hint
Choose a number $s$ between $|f'(p)|$ and $1$. How near to $p$ is the factor smaller than $s$ in size?
+++ Another hint
Why may one use the same $s$ again in the next step?
+++ Ours
Let $|f'(p)| < s < 1$. The factor tends to $f'(p)$ as $x$ comes near $p$. So there is a distance $r$ such that the factor is at most $s$ in size for all $x \ne p$ that are nearer than $r$. Take such an $x$. After one step the error is at most $s$ times as large. If the new point is $p$ itself, all later errors are $0$. If not, it is again nearer than $r$, and the same is true for the next step, and so on. In both cases the error after $n$ steps is at most $s^nr$, and this tends to $0$.
:::

It is a trap that closes itself: *the first step makes sure that the second one is allowed.* If the multiplier is larger than $1$ in size, the same argument shows that the error grows as long as one is near. So every start near $p$, except $p$ itself, has to leave the neighbourhood at some time.

:::law The multiplier
Let $f(p) = p$, and let $f$ have the derivative $\lambda$ at $p$. If $|\lambda| < 1$, everything that starts near enough to $p$ [tends to $p$](A:top.fixed.multiplier), and in the end each step multiplies the error by nearly $\lambda$, unless one has arrived exactly. If $|\lambda| > 1$, everything near $p$ except $p$ itself gets at least a certain distance away at some time.
:::

A multiplier also has a price. Once one is near $\varphi$, each step of $1 + \frac1x$ leaves about $0.382$ of the error. Five steps leave about $0.008$, so they bring about two new digits. (Far away it can be different. From $0.01$ the first step makes the distance larger.)

:::try price
The number $\varphi$ also stays put under $x \mapsto \sqrt{1 + x}$. Begin both walks with the same tiny error, and calculate exactly. Which of the two steps gives more digits in a hundred steps?
+++ Ours
The derivative of $\sqrt{1 + x}$ is $\frac1{2\sqrt{1 + x}}$. At $\varphi$ the root is $\varphi$ itself, so the multiplier is $\frac1{2\varphi} = 0.309\dots$ This is smaller than $0.382$. The power $0.309^{100}$ is about $10^{-51}$, and $0.382^{100}$ is about $10^{-42}$. So for a tiny first error the root wins, by about nine digits in a hundred steps.
:::

:::read R:dev.top.fixed.multiplier.cosine-key | Which number tells whether a resting point pulls or pushes?
The same for the cosine key of a calculator, and for a cycle, which has one multiplier for all its points.
:::

:::found
Near a point that stays put each step multiplies the error by nearly the same number, the slope. If it is smaller than $1$ in size, one comes in. If it is larger, one has to leave, unless one stands exactly on the point.
:::

# Turn, shift, multiply
@ Can one write the numbers so that *nearly* becomes *exactly*?

Near $\varphi$ the step $1 + \frac1x$ multiplies the error by nearly $-\frac1{\varphi^2}$. Near the other point, $-\frac1\varphi$, it multiplies by nearly $-\varphi^2$. The one number is one over the other. Perhaps one can look at both distances at once.

:::try names
Give each number $x$ except $-\frac1\varphi$ a new name, a new *coordinate*:
$$u = \frac{x - \varphi}{x + \frac1\varphi} .$$
Which name has $1 + \frac1x$?
+++ A hint
You know the numerator of the new name already. For the denominator use $1 + \frac1\varphi = \varphi$.
+++ Ours
The numerator becomes $-\frac{x - \varphi}{\varphi x}$. The denominator becomes $1 + \frac1x + \frac1\varphi = \varphi + \frac1x = \frac{\varphi\,(x + \frac1\varphi)}x$. The $x$ cancels, and the new name is
$$-\frac1{\varphi^2}\cdot\frac{x - \varphi}{x + \frac1\varphi} = -\frac1{\varphi^2}\,u .$$
Exactly, for every $x$ except $0$ and $-\frac1\varphi$.
:::

In the new names the step is a multiplication, nothing else. And with this we see at once what we have only observed. The names $\left(-\frac1{\varphi^2}\right)^n u$ tend to $0$, whatever $u$ is. And one can go back from the names to the numbers: solving for $x$ gives $x - \varphi = \sqrt5\,\frac u{1 - u}$, and this tends to $0$ if $u$ does. *So every walk comes in to $\varphi$, from however far away*, with two exceptions. One is the walk that begins at $-\frac1\varphi$ and stays there. The others are the walks that meet the number $x = 0$, where the calculator refuses. Where do they begin? For $y \ne 1$ the only number that goes to $y$ is $\frac1{y - 1}$, and no number goes to $1$. So go backwards from $0$: before it comes $-1$, then $-\frac12$, $-\frac23$, $-\frac35$ and so on. This never ends, since all of them are negative. Apart from $0$, each of these numbers is a Fibonacci number divided by the next one, with a minus sign, and all such quotients occur. For before $-\frac ab$ comes $\frac1{-\frac ab - 1} = -\frac b{a + b}$.

:::try fibonacci
The names know the Fibonacci numbers. Let $F_1 = F_2 = 1$ and let each one be the sum of the two before it. Show that
$$F_{m + 1} - \varphi F_m = \left(-\frac1\varphi\right)^m \quad\text{and}\quad F_{m + 1} + \frac1\varphi F_m = \varphi^m ,$$
and find a formula for $F_m$.
+++ A hint
What becomes of the first expression if one goes from $m$ to $m + 1$? Use $1 - \varphi = -\frac1\varphi$.
+++ Ours
For $m = 1$ the first one is $1 - \varphi = -\frac1\varphi$, and the second one is $1 + \frac1\varphi = \varphi$. From $m$ to $m + 1$ the first one becomes
$$F_{m + 1} + F_m - \varphi F_{m + 1} = -\frac1\varphi F_{m + 1} + F_m = -\frac1\varphi\,(F_{m + 1} - \varphi F_m) ,$$
so it is multiplied by $-\frac1\varphi$. In the same way the second one becomes $F_{m + 1} + F_m + \frac1\varphi F_{m + 1} = \varphi F_{m + 1} + F_m = \varphi\,(F_{m + 1} + \frac1\varphi F_m)$.

Subtract the first from the second. On the left there is $\left(\varphi + \frac1\varphi\right)F_m = \sqrt5\,F_m$. So
$$F_m = \frac1{\sqrt5}\left(\varphi^m - \left(-\frac1\varphi\right)^m\right) .$$
The new name of $\frac{F_{m + 1}}{F_m}$ is the quotient of the two expressions.
:::

So the whole number $F_m$ is $\frac1{\sqrt5}\left(\varphi^m - \left(-\frac1\varphi\right)^m\right)$. A row of whole numbers, calculated with $\sqrt5$! This is *Binet's formula*, and it fell out of the question what happens near a point that stays put.

Now we change the step a little. Let $a$ be a number and take
$$x \;\mapsto\; a - \frac1x .$$
For $a = 1$ begin with $2$. You get $\frac12$, then $-1$, then $2$ again. And with $3$ you get $\frac23$, $-\frac12$, $3$. This walk does not come nearer to anything. It returns to its beginning.

:::piece mill
:::

*The line of all numbers is bent into a circle, with $0$ at the bottom and the infinitely large numbers at the top. On the right are the same points under new names that suit the step, as far as they fit into the picture. Which names these are, we shall find out. For* $a > 2$ *there are two lines, for names above and below* $0$*. The scale there is one of powers of ten, so the names* $0$ *and* $\infty$ *have no place on it. Take a few steps for each* $a$*, and go slowly with* $a$ *over* $2$*. The numbers and angles in the words are rounded, so they do not decide whether a walk ever comes back.*

If $x = 0$, the step gives $\infty$, and from $\infty$ it goes to $a$. On the circle this is a place like the others. So here every walk can go on for ever.

:::try three
Show that for $a = 1$ every number is back after three steps. Find an $a$ for which every number is back after four steps, and none of them before.
+++ A hint
Calculate two steps of $a - \frac1x$ as one fraction. If four steps are to change nothing, two steps are undone by two steps.
+++ Ours
For $a = 1$ one step gives $\frac{x - 1}x$, the second one $1 - \frac x{x - 1} = -\frac1{x - 1}$, and the third one $1 + (x - 1) = x$.

In general two steps give $a - \frac x{ax - 1} = \frac{(a^2 - 1)x - a}{ax - 1}$. For $a = \sqrt2$ this is $y = \frac{x - \sqrt2}{\sqrt2\,x - 1}$. Solve this for $x$: from $\sqrt2\,xy - y = x - \sqrt2$ we get $x = \frac{y - \sqrt2}{\sqrt2\,y - 1}$, the same formula. So two steps are undone by two steps, and four steps change nothing. And no number is back before. If one were back after one step, it would be back after two. If it were back after three and after four, it would be back after one. So it is enough to look at two steps. They take $\infty$ to $\frac1{\sqrt2}$. And a number $x$ that is back after two steps satisfies $\sqrt2\,x^2 - x = x - \sqrt2$, that is $x^2 - \sqrt2\,x + 1 = 0$. But this is $\bigl(x - \frac1{\sqrt2}\bigr)^2 + \frac12 = 0$, which is impossible.

Where a denominator is $0$, follow the circle. For $a = 1$ the places $0$, $\infty$ and $1$ follow each other in a ring.
:::

What is going round here? The formula of addition for the sine knows it.

:::try turn
Let $a = 2\cos\theta$ with $0 < \theta < \pi$. Every number has the form $x = \dfrac{\sin(t + \theta)}{\sin t}$ for some $t$, and $t = 0$ gives $\infty$. Show that the step only changes $t$ into $t + \theta$. For which $\theta$ does everything come back?
+++ A hint
$\sin(t + 2\theta) + \sin t = 2\sin(t + \theta)\cos\theta$.
+++ Ours
$$2\cos\theta - \frac{\sin t}{\sin(t + \theta)} = \frac{2\cos\theta\sin(t + \theta) - \sin t}{\sin(t + \theta)} = \frac{\sin(t + 2\theta)}{\sin(t + \theta)}$$
This is the same expression with $t + \theta$ in place of $t$. And every number can be written so, since $x = \cos\theta + \sin\theta\,\frac{\cos t}{\sin t}$, and the quotient of cosine and sine takes every value once as $t$ goes from $0$ to $\pi$. (For $t = 0$ it is $\infty$.)

Two values of $t$ that differ by $\pi$ give the same $x$. So after $n$ steps everything is back if and only if $n\theta$ is a multiple of $\pi$. For $\theta = \frac\pi3$ we have $a = 1$ and three steps. For $\frac\pi4$ we have $a = \sqrt2$ and four. For $\frac\pi5$ the number $a$ is $2\cos 36° = \varphi$, and one is back after five steps. If $\theta$ is no fraction of $\pi$, nobody ever comes back.
:::

So $t$ is the good new name here, and the step is a turn. As $t$ and $t + \pi$ belong to the same number, the way once round the circle is only $\pi$ long in $t$. In the picture on the right $2t$ is drawn, and each step turns by $2\theta$.

A number stays put if $x = a - \frac1x$, that is $x^2 - ax + 1 = 0$. For $a$ between $-2$ and $2$ no real number does. For $a > 2$ there are two, and their product is $1$. And at $a = 2$, on the border, there is only $x = 1$, and the slope of $2 - \frac1x$ is $\frac1{1^2} = 1$ there. The multiplier is $1$, and the law says nothing. Begin with $3$:
$$3,\ \tfrac53,\ \tfrac75,\ \tfrac97,\ \tfrac{11}9,\ \dots$$

:::try shift
Find new names for the numbers in which the step $2 - \frac1x$ only adds something. What happens to a start a little above $1$, and to one a little below?
+++ A hint
Write $\frac{11}9 = 1 + \frac29$, and the others in the same way. What do you see if you take one over the error $x - 1$?
+++ Ours
Let $t = \frac1{x - 1}$. The new error is $1 - \frac1x = \frac{x - 1}x$, and one over it is $\frac x{x - 1} = 1 + \frac1{x - 1}$. So $t$ goes to $t + 1$. *The step is a shift.*

If $x$ is a little above $1$, then $t$ is large and positive, and becomes larger. So $x$ comes in to $1$, and slowly: after $n$ steps the distance is $\frac1{t + n}$. The distance is at most a tenth of that at the step $n$ as soon as the number of steps is at least $10n + 9t$, so for the first time after $\lceil 10n + 9t\rceil$ steps. In the long run this is about ten times as many.

If $x$ is a little below $1$, then $t$ is a large negative number, for example $-100$. For a hundred steps it goes up to $0$, and the distance to $1$ grows. The walk passes through $0$ and $\infty$ or jumps over them, and comes in to $1$ from the other side.
:::

So one small formula has all three faces. For $a > 2$ there are two points that stay put, $p > 1$ and $\frac1p$. The first one has the multiplier $\frac1{p^2}$ and pulls, the other one has $p^2$ and pushes, and in good names the step is a *multiplication*: with $u = \frac{x - p}{x - 1/p}$ it goes from $u$ to $\frac1{p^2}\,u$. (Calculate it as before: with $a = p + \frac1p$ the new numerator is $\frac1p\cdot\frac{x - p}x$ and the new denominator $p\cdot\frac{x - 1/p}x$. The number $\frac1p$ has the name $\infty$.) For $a = 2$ they have run together into one point with the multiplier $1$, and the step is a *shift*. For $-2 < a < 2$ no point of the line stays put any more, and the step is a *turn*. (Among the complex numbers there are still two, $\cos\theta + i\sin\theta$ and $\cos\theta - i\sin\theta$. Their multipliers $\cos2\theta - i\sin2\theta$ and $\cos2\theta + i\sin2\theta$ have the absolute value $1$ and are never $1$ itself. For $a \le -2$ it is as for $-a$, with the signs of the numbers changed.)

:::read R:dev.top.fixed.slow.hundred-times-as-many | How slowly does an orbit arrive when the derivative is one?
One over the distance as a ruler, or one over a power of it. For the sine key it is the square.
:::

With other names one can make many things simpler. But something resists.

:::try kept
Let $h$ be a change of names with $h(p) = q$ that has a derivative $h'(p) \ne 0$. Let the steps $f$ and $g$ have derivatives at $p$ and at $q$. Suppose that $h$ turns $f$ with $f(p) = p$ into $g$: if $x$ goes to $f(x)$, then $h(x)$ goes to $h(f(x)) = g(h(x))$. Show that $f$ at $p$ and $g$ at $q$ have the same multiplier.
+++ Ours
Differentiate $h(f(x)) = g(h(x))$ at $p$ with the chain rule: $h'(f(p))\,f'(p) = g'(h(p))\,h'(p)$. As $f(p) = p$, this says $h'(p)\,f'(p) = g'(q)\,h'(p)$, and one can divide by $h'(p)$.
:::

So the multiplier is not a property of the way in which we write the numbers. It belongs to the motion. *No change of names with a slope other than* $0$ *can alter it.* (Two steps that differ only by such a change of names are called *conjugate*.)

:::answer 1
Once more, with what you know now. **What happens near a point that stays put?**
:::

:::read R:dev.ana.complex-dynamics.koenigs.where-is-the-circle | Can new coordinates turn a map exactly into multiplication by one number?
Good names exist much more often than for these fractions: near a point whose multiplier is neither $0$ nor $1$ in absolute value, for every function that is differentiable in the complex sense.
:::

:::found
The step $a - \frac1x$ is a multiplication, a shift or a turn, if the numbers get good names. The multiplier is the same in all names that have a slope other than $0$.
:::

# Five friends in a field
@ Which number is the factor if the error has many parts?

Five friends stand in a field, wherever they like, and a long rope leads from each to the next one, and from the fifth back to the first. At a signal each of them walks to the middle of the rope that leads to the next friend. New ropes, new signal, and so on.

:::piece field
:::

*Pull the corners about. Make a real tangle, with ropes that cross. Then let them walk. The picture on the right is enlarged after each signal, so that it does not vanish.*

:::try tangle
What becomes of the five friends? And what becomes of the *form* that they make, however crooked it was?
+++ Ours
They come together in one point. But while the form becomes smaller, it becomes beautiful! In the enlarged picture nearly every tangle turns after some signals into a pentagon that looks like a regular one seen at a slant. After that its outline seems only to turn upside down at each signal, while the friends move on along it.
:::

:::try middle
Which point do they come to?
+++ A hint
Is there something that is the same before and after the signal?
+++ Ours
Let $P_0, \dots, P_4$ be the places, as arrows from some point. The new places are $\frac{P_0 + P_1}2, \frac{P_1 + P_2}2, \dots, \frac{P_4 + P_0}2$. Their sum is again $P_0 + \dots + P_4$, since each place is used twice by half. So the mean of the five places, their *centre*, stays put. If they come together at all, it must be there.
:::

The mean of the five places never moves. Call it the *centre*. From now on let it be the zero point, so that $P_0 + P_1 + P_2 + P_3 + P_4 = 0$. The error now consists of ten numbers, two for each friend. Which number is it multiplied by? There is no single one, and we have to look for forms of a special kind.

The walk itself both shrinks and turns, and this is in the way. But look at two signals together. The friend who began at $P_{k - 1}$ then stands at
$$\frac{P_{k - 1} + 2P_k + P_{k + 1}}4 .$$
This is one half of the place of the next friend, and a quarter of the sum of that friend's two neighbours. So all depends on this sum. Let $N$ be the rule that gives to each friend the sum of the two neighbours: $N_k = P_{k - 1} + P_{k + 1}$, where one counts round in a ring. For which forms does $N$ do nothing but multiply by a number?

:::try twice
Apply $N$ twice. Show that $N(N(P)) + N(P) = P$. Where have you seen this equation?
+++ A hint
Write down what the friend with the number $2$ gets from $N(N(P))$. The friends have the numbers $0$ to $4$.
+++ Ours
The friend $k$ gets from $N(N(P))$ the sum of $N_{k - 1} = P_{k - 2} + P_k$ and $N_{k + 1} = P_k + P_{k + 2}$. Adding $N_k$ gives
$$P_{k - 2} + P_{k - 1} + 2P_k + P_{k + 1} + P_{k + 2} .$$
All five occur here, and $P_k$ once more. As the sum of all five is zero, $P_k$ is left.

If the friends do not all stand in one point and $N$ multiplies their form by a number $t$, then $t^2 + t = 1$. With $x = -t$ this is $x^2 = x + 1$, the equation of the golden ratio. So $x = -\frac1\varphi$ or $x = \varphi$, that is, $t = \frac1\varphi$ or $t = -\varphi$.
:::

So if the friends do not all stand in the centre, $N$ can multiply their form only by $\frac1\varphi$ or by $-\varphi$. Are there enough forms of these two kinds?

:::try split
Show that every form $P$ with the centre $0$ is a sum $P = A + B$ of two forms with $N(A) = \frac1\varphi A$ and $N(B) = -\varphi B$.
+++ A hint
From $A + B = P$ and $\frac1\varphi A - \varphi B = N(P)$ one can calculate $A$ and $B$.
+++ Ours
The two equations give $A = \frac{\varphi P + N(P)}{\sqrt5}$ and $B = \frac{\frac1\varphi P - N(P)}{\sqrt5}$, because $\varphi + \frac1\varphi = \sqrt5$. Their sum is $P$. And with $N(N(P)) = P - N(P)$ we get
$$N(A) = \frac{\varphi N(P) + P - N(P)}{\sqrt5} = \frac{\frac1\varphi N(P) + P}{\sqrt5} = \frac1\varphi A ,$$
since $\varphi - 1 = \frac1\varphi$. In the same way
$$N(B) = \frac{\frac1\varphi N(P) - P + N(P)}{\sqrt5} = \frac{\varphi N(P) - P}{\sqrt5} = -\varphi B .$$
:::

What do $A$ and $B$ look like? In a *regular* pentagon around $0$ the two neighbours of a corner lie symmetrically to it, and their sum is $2\cos 72°$ times the corner. This number is positive, and only $\frac1\varphi$ and $-\varphi$ are possible. So it is $\frac1\varphi$. If one jumps over a corner each time and gets a regular *star*, the sum of the neighbours is $2\cos 144°$ times the corner. This is negative, so it is $-\varphi$.

:::try slant
Let $A$ be a form with $N(A) = \frac1\varphi A$. Show that it is a regular pentagon that was stretched and slanted: some linear map of the plane carries the regular pentagon to $A$.
+++ A hint
If you know $A_0$ and $A_1$, do you know the others?
+++ Ours
$A_{k + 1} = \frac1\varphi A_k - A_{k - 1}$. So $A_0$ and $A_1$ determine all the others. Let $R$ be the regular pentagon. Its corners satisfy the same rule. As $R_0$ and $R_1$ do not lie on one line through $0$, there is exactly one linear map $S$ with $S(R_0) = A_0$ and $S(R_1) = A_1$. The points $S(R_k)$ satisfy the rule too, because $S$ is linear. So $S(R_k) = A_k$ for all $k$.
:::

In the same way $B$ is a regular star, stretched and slanted by another map. (Both maps may also press everything flat onto a line or a point.) *Every tangle of five is a slanted pentagon plus a slanted star.*

Now back to the walk. If $P = A + B$, then after the signal the form is the sum of what has become of $A$ and of $B$. (A rule that respects sums, and multiples too, is called *linear*. Taking middles does both.) So we may let the two parts walk alone.

:::try race
What does the signal do to a regular pentagon, and what to a regular star? How do the two parts shrink, and how do they turn? What follows for the form?
+++ A hint
The middle of a side of the regular pentagon is seen from the centre at an angle of $36°$ to the corner. How far away is it?
+++ Ours
The middles of the sides of a regular pentagon form a regular pentagon again, turned by $36°$, and the distance from the centre is multiplied by $\cos 36° = \frac\varphi2 = 0.809\dots$ In the star two friends who follow each other are seen at an angle of $144°$ from the centre. The middle between them is seen at $72°$ from each of the two, and its distance from the centre is $\cos 72° = \frac1{2\varphi} = 0.309\dots$ times theirs. So the middles form a regular star again, turned by $72°$. 

For the slanted forms, first take the middles and then slant, since a linear map carries middles to middles. One must not turn the slanted form itself. But a turn by $36°$ is three corners further and then half a turn, since $3\cdot72 - 180 = 36$. And in the star a turn by $72°$ is three friends further, since $3\cdot144 - 360 = 72$. So for the slanted forms the signal gives
$$A_k \mapsto -\cos 36°\cdot A_{k + 3} , \qquad B_k \mapsto \cos 72°\cdot B_{k + 3} .$$

Both parts go to $0$, so all friends come as near to the centre as you like. But the star is faster. Let the *size* of a form be the square root of the sum of the squares of its five distances from the centre. It does not depend on the numbers of the friends. If $A$ is not $0$, then in each step the size of $B$, divided by the size of $A$, is multiplied by exactly
$$\frac{\cos 72°}{\cos 36°} = \frac1{2\varphi}\cdot\frac2\varphi = \frac1{\varphi^2} \approx 0.38197 .$$
So if the pentagon $A$ was there at all, one sees only $A$ after a while in the enlarged picture. The star never vanishes quite, if it was there, but it becomes too small to be seen.
:::

At each signal the star shrinks more than the pentagon, by the factor $\frac1{\varphi^2}$. This is the number from the calculator! In its good names the step $1 + \frac1x$ makes the distance from the name of the golden ratio smaller by exactly the same factor as a signal makes the star, compared with the pentagon (if the pentagon is there at all).

Here is the same field once more, with the two parts drawn in the enlarged picture. The line under it says how large the star is, compared with the pentagon.

:::piece parts
:::

*Begin with a tangle that is nearly a star.*

Most steps are not linear. But let $F(p) = p$, and let $F$ be differentiable at $p$. Then the derivative is a matrix, made of all the partial derivatives, and $F$ carries a small error $e$ to this matrix times $e$, up to something that is small even compared with $e$. The vectors other than $0$ that the matrix only multiplies by a number are its *eigenvectors*, and their factors are the *eigenvalues*. They can be complex numbers, and then the vectors have complex entries. For a real matrix $M$ a factor $a + ib$ with $b \ne 0$ comes together with its conjugate. Let $u + iv$ be a vector for it, with real $u$ and $v$. If one compares the real and the imaginary parts, one gets $Mu = au - bv$ and $Mv = bu + av$. Neither of $u, v$ is a multiple of the other, for otherwise a real vector other than $0$ would have a factor that is not real. So $M$ keeps the plane of $u$ and $v$. In the coordinates that belong to these two vectors it is a turn, together with a multiplication by $\sqrt{a^2 + b^2}$.

So it is in the field. Let $\omega = \cos 72° + i\sin 72°$, and let the friend $k$ have the number $\omega^{jk}$ for a fixed $j$. The mean of this number and the next one is $\frac{1 + \omega^j}2$ times the number. So $j = 0, 1, 2, 3, 4$ gives five eigenvalues. For $j = 0$ it is $1$. This is the centre. For $j = 1$ and $4$ the absolute value is $\cos 36°$, as for the pentagon, and for $j = 2$ and $3$ it is $\cos 72°$, as for the star. (The place of a friend has two coordinates, and each of them follows this rule. So each factor counts twice.)

:::law The eigenvalues
Let $F$ be a step in the space $\mathbb R^d$, for example in the plane, let $F(p) = p$, and let $F$ be differentiable at $p$. If all eigenvalues of its matrix at $p$ are smaller than $s < 1$ in absolute value, then [there is a number $C$](A:top.fixed.eigenvalues) such that everything near enough to $p$ has at most $C\,s^n$ times its first distance from $p$ after $n$ steps. If one eigenvalue is larger than $1$ in absolute value, then some points as near to $p$ as you like get at least a certain distance away.
:::

The number $C$ cannot be left out. At first the error may grow, even if all eigenvalues are small: the linear step $(x, y) \mapsto \left(\frac x2 + 100y, \frac y2\right)$ has only the eigenvalue $\frac12$, and it carries $(0, 1)$ to $(100, \frac12)$. If one factor is larger than $1$ in absolute value and another one smaller, some starts can come in while others go away. For the walk of the friends the factors tell still more than *whether* one comes in: they tell *with which face*. This step is linear and splits exactly into its parts, and in the end one sees only the slowest part, if it was there at all.

:::try four
What happens with four friends? After how many signals is the form a parallelogram, and why? And what becomes of them then?
+++ A hint
Take the centre as zero. What is $P_0 + P_2$, compared with $P_1 + P_3$?
+++ Ours
After a single signal. As the centre is $0$, we have $P_0 + P_2 = -(P_1 + P_3)$. The new places $Q_0 = \frac{P_0 + P_1}2$ and $Q_2 = \frac{P_2 + P_3}2$ have the sum $\frac{P_0 + P_1 + P_2 + P_3}2 = 0$, so $Q_2 = -Q_0$, and in the same way $Q_3 = -Q_1$. This is a [parallelogram](A:geo.plane.varignon), perhaps a flat one.

Here too the form has two parts. Let $D = \frac{P_0 + P_2}2$, so that $-D = \frac{P_1 + P_3}2$. In one part the friends stand by turns at $D$ and at $-D$. The middles are all $0$: this part has the factor $0$, and it is gone after one step. What is left after taking it away is $\frac{P_0 - P_2}2$, $\frac{P_1 - P_3}2$ and the negatives of these two, a parallelogram.

And then? Two signals carry the friend $k$ to $\frac{P_k + 2P_{k + 1} + P_{k + 2}}4$. In a parallelogram round $0$ we have $P_{k + 2} = -P_k$, so this is $\frac12P_{k + 1}$. Every two signals the same parallelogram is there again, half as large, with each friend one corner further. So all four come in to the centre.
:::

:::read R:dev.top.fixed.eigenvalues.beyond-a-million | What do the eigenvalues promise, and what do they not promise?
A step whose eigenvalues at $0$ are small and which leads from $(0, 1)$ beyond a million all the same. And another ruler, in which its linear part makes every vector other than $0$ shorter, so that everything near enough comes in.
:::

:::found
An error with many parts can have several factors. (Not every error is a sum of parts with one factor each.) If all are smaller than $1$ in absolute value, everything near comes in. If one is larger, some points as near as you like go away. In the walk of the five friends the slowest part leaves its form behind: a slanted pentagon, unless this part was missing at the beginning.
:::

# The computer that is wrong
@ What if one part pulls and another one pushes?

Here is a calculation that goes wrong on the usual computers, and with thirty digits too. Begin with the two numbers $2$ and $-4$, and calculate each further number from the two before it:
$$\text{new} = 111 - \frac{1130}{\text{last}} + \frac{3000}{\text{last}\cdot\text{the one before}}$$
The French computer scientist Jean-Michel Muller [presented this rule](https://www.tuhh.de/ti3/paper/rump/Ru20b.pdf) in 1989, with another beginning.

:::piece machine
:::

*On the left the computer keeps so many digits after each step. On the right it calculates with exact fractions. Both are shown rounded to eight places after the point, so* $100.00000000$ *can still differ a little from* $100$*.*

:::try wrong
Take $8$ digits, then $16$, then $30$. Where does the calculation with digits end, and where does the exact one? Does it help to take more digits?
+++ Ours
With digits it ends at $100$ each time, as if it were certain of it. The exact numbers seem to go to $6$. For a while the two nearly agree. With more digits the agreement lasts longer, but the end is the same.
:::

What looks like a mystery is a question about points that stay put. The state here is a pair, the last number and the one before it.

:::try rests2
Which numbers can stay for ever in this rule?
+++ A hint
Put $u$ in all places and multiply by $u^2$. One solution is $100$.
+++ Ours
$u^3 = 111u^2 - 1130u + 3000$. As $5 + 6 + 100 = 111$ and $5\cdot6 + 5\cdot100 + 6\cdot100 = 1130$ and $5\cdot6\cdot100 = 3000$, this says $(u - 5)(u - 6)(u - 100) = 0$. So there are three such numbers, $5$, $6$ and $100$.
:::

The Fibonacci numbers were hidden behind $1 + \frac1x$. Here too the numbers are quotients.

:::try quotients
Write each number of our row as a quotient $\frac{w_{n + 1}}{w_n}$, with $w_0 = 1$, so that $w_1 = 2$ and $w_2 = -8$. What does the rule say about the $w_n$? Show that $w_n = 4\cdot5^n - 3\cdot6^n$.
+++ A hint
Multiply the rule by $w_{n + 2}$, where the last number is $\frac{w_{n + 2}}{w_{n + 1}}$.
+++ Ours
The last number is $\frac{w_{n + 2}}{w_{n + 1}}$ and the one before it $\frac{w_{n + 1}}{w_n}$. Their product is $\frac{w_{n + 2}}{w_n}$. So the rule, multiplied by $w_{n + 2}$, says
$$w_{n + 3} = 111\,w_{n + 2} - 1130\,w_{n + 1} + 3000\,w_n .$$
This is linear. The powers $5^n$, $6^n$ and $100^n$ satisfy it, because $5$, $6$ and $100$ satisfy $u^3 = 111u^2 - 1130u + 3000$, and so does every sum $\alpha\,100^n + \beta\,6^n + \gamma\,5^n$.

For $n = 0, 1, 2$ the formula $4\cdot5^n - 3\cdot6^n$ gives $1$, $20 - 18 = 2$ and $100 - 108 = -8$. These are the right three numbers, and they determine all the others. None of the $w_n$ is $0$, since $4 \cdot 5^n$ is $3\cdot6^n$ for no $n$: the first is not divisible by $3$. So the quotients exist.
:::

In the quotient
$$\frac{4\cdot5^{n + 1} - 3\cdot6^{n + 1}}{4\cdot5^n - 3\cdot6^n}$$
the sixes win against the fives in the long run, and it tends to $6$. The computer is wrong.

:::try hundred
Why does the computer go to $100$? And why does it help so little to take more digits?
+++ A hint
What does a tiny change do to the three numbers $\alpha$, $\beta$, $\gamma$?
+++ Ours
In our row the part with $100^n$ is missing altogether, $\alpha = 0$. Suppose that one number is rounded once, and that everything after it is exact. Then the row goes on as another one, with a tiny $\alpha$, which in general is not $0$. And however small it is: $\alpha\,100^n$ wins against $6^n$ in the end, and the quotient tends to $100$, as long as no $w_n$ is $0$.

The computer rounds in every step, and each time $\alpha$ changes a little. So this explains why the row is so sensitive, but it does not prove where the computer ends. For our three cases the calculation itself shows it. With $8$, $16$ and $30$ digits the numbers $19$ and $20$, $31$ and $32$, $55$ and $56$ are exactly $100$, and after two numbers $100$ the rule gives $100$ for ever.

Compared with the part with $6^n$ this part grows in each step by the factor $\frac{100}6 \approx 16.7$. One more digit in the machine makes the first $\alpha$ about ten times smaller. So we expect that the two rows part visibly less than one step later on average, by about $\frac{\log 10}{\log(100/6)} \approx 0.8$. How it is in a single case depends on the rounding. The two numbers that are exactly $100$ come later still, since the row has to come near to $100$ up to its last digit.
:::

What lies near the number $6$, then? If the last number and the one before are both $6$, everything stays. Let one be a little wrong. The error of the quotients has a part that comes from $5^n$ and one that comes from $100^n$. In each step the first is multiplied by nearly $\frac56$, and the second by nearly $\frac{100}6$, as long as the error is small. *One direction pulls, and the other one pushes.* Such a point is called a *saddle*, after the seat on a horse: a ball on it comes back from the front and the back, and falls off to the sides.

One can also find these factors without the $w_n$. The pair $(u, v)$ goes to $\left(v,\ 111 - \frac{1130}v + \frac{3000}{uv}\right)$. The partial derivatives at $(r, r)$ give a matrix with the rows $(0, 1)$ and $\left(-\frac{3000}{r^3},\ \frac{1130}{r^2} - \frac{3000}{r^3}\right)$. Let $s$ and $t$ be the other two of the numbers $5$, $6$, $100$. Then $\frac{3000}r = st$ and $1130 = r(s + t) + st$. So the sum of the two eigenvalues is $\frac{s + t}r$ and their product $\frac{st}{r^2}$, and the eigenvalues are $\frac sr$ and $\frac tr$.

Near $100$ the factors are $\frac6{100}$ and $\frac5{100}$, so everything near comes in, and fast. Near $5$ they are $\frac65$ and $20$, and everything is pushed away except the pair $(5, 5)$ itself.

:::try curve
Which beginnings $(u, v)$ lead to $6$ all the same? Show that they lie on a curve in the plane, $v = 11 - \frac{30}u$, and that the row stays on this curve.
+++ A hint
The part with $100^n$ must be missing. Which linear rule is satisfied by $\beta\,6^n + \gamma\,5^n$?
+++ Ours
The three numbers $w_0 = 1$, $w_1 = u$ and $w_2 = uv$ determine $\alpha$, $\beta$ and $\gamma$, because $5$, $6$ and $100$ are different: these are three equations for three unknowns, with the columns $(1, r, r^2)$ for $r = 100, 6, 5$, and the determinant is, up to its sign, the product of the three differences $100 - 6$, $100 - 5$ and $6 - 5$. This is not $0$.

Suppose that $\alpha = 0$. The numbers $5$ and $6$ satisfy $t^2 = 11t - 30$. So $w_{n + 2} = 11w_{n + 1} - 30w_n$. Dividing by $w_{n + 1}$ we get for the quotients
$$\text{new} = 11 - \frac{30}{\text{last}} .$$
So $v = 11 - \frac{30}u$, and the same holds for each following pair. Conversely let $v = 11 - \frac{30}u$. With $w_0 = 1$, $w_1 = u$ and $w_2 = uv = 11u - 30$ there are $\beta$ and $\gamma$ with $\beta + \gamma = 1$ and $6\beta + 5\gamma = u$, and $\beta\,6^n + \gamma\,5^n$ has the right three first members. So $\alpha = 0$.

On this curve $\alpha = 0$ and $\beta = u - 5$. So for $u \ne 5$ the quotients tend to $6$, and for $u = 5$ they are all $5$. Outside the curve $\alpha \ne 0$, and they tend to $100$. (We leave out the beginnings for which some $w_n$ is $0$.) Our beginning lies on the curve, since $11 - \frac{30}2 = -4$.
:::

A curve has room for infinitely many points, and yet nobody hits it by chance. A dart whose place in the plane has a probability density misses it with probability $1$, because the curve has the area $0$. And if one stands on it, one rounded digit is in general enough to leave it. It is a path along a mountain ridge.

:::law Who comes in to a saddle
Let $F$ be a step in the space $\mathbb R^d$, for example in the plane, let $F$ be continuously differentiable near $p$, and let $F(p) = p$. If no eigenvalue at $p$ has the absolute value $0$ or $1$, then one can measure lengths so that for every small enough ball round $p$ the following holds. The points whose whole way stays in the ball form [a piece of a space with continuous first derivatives](A:top.hyperbolic-dynamics.stable) through $p$. It has as many dimensions as there are eigenvalues smaller than $1$ in absolute value, each counted as often as it occurs: with one it is a curve, with two a surface, with none only the point $p$, and if all are smaller than $1$, it is the whole ball. All its points tend to $p$. All other points of the ball leave the ball at some time. (They may come back later.)
:::

:::try cure
Find a way to calculate the row $2, -4, \dots$ on the same computer such that it comes in to $6$ or very near to it. Why does it work now?
+++ Ours
Use the curve: calculate $\text{new} = 11 - \frac{30}{\text{last}}$. This step is of the kind that we know. The points that stay put are $5$ and $6$, and the derivative $\frac{30}{x^2}$ is $\frac{30}{36} = \frac56$ at $6$. So $6$ pulls. From $-4$ the next number is exactly $18.5$. For $x$ from $6$ to $18.5$ the new number lies between $6$ and $10$, and rounding keeps it in this range. There $\left(11 - \frac{30}x\right) - 6 = \frac5x\,(x - 6)$, and $\frac5x \le \frac56$. If each rounding makes an error of at most $\epsilon$, then the distance $e$ from $6$ becomes at most $\frac56e + \epsilon$. So $j$ steps after $18.5$ it is at most $\left(\frac56\right)^j \cdot 12.5 + 6\epsilon$, in the end hardly more than six times the error of one rounding. (With $8$ digits this row stops at $6.0000002$.) The direction that pushes does not occur in a step with only one number.
:::

Two calculations with the same exact result. In one of them each error of rounding fades away, while new small ones come, and in the other they take over the government. *It is not enough that a formula is true. One has to ask what happens near it.*

:::answer 2
Once more. **What happens near a point that stays put?**
:::

:::read R:dev.top.hyperbolic-dynamics.stable.who-comes-in | Which points still come in when one direction pulls and another pushes?
How one finds such a curve if no formula helps: with the whole future as the unknown.
:::

:::found
Those whose whole way stays near a saddle come in to it, and they stand on a curve or a surface of fewer dimensions. All others near it go away first, whether they come back later or not. A computer that rounds can fall off the curve, and then the part that grows takes over.
:::

# Rock, paper, lizard
@ Who decides when the factors say nothing?

In the west of North America lives a small lizard whose males have throats in three colours. The orange ones are strong and hold large territories. The blue ones cannot stand up to them, but they fend off the yellow ones. And the yellow ones hold no territory at all. They look like females and sneak into the large territories of the orange ones. Orange beats blue, blue beats yellow, yellow beats orange. Barry Sinervo and Curtis Lively [reported in 1996](https://www.nature.com/articles/380240a0) that the shares of the three colours went up and down over six years in the field.

Let us make a model as simple as possible. Let $x$, $y$, $z$ be the shares of three kinds in a population, with $x + y + z = 1$. The first kind beats the third, the second beats the first, and the third beats the second, like rock, paper and scissors. (Orange is rock, yellow is paper, blue is scissors.) Who meets a weaker one wins a point, who meets a stronger one loses a point. So on average the kinds get
$$a = z - y , \qquad b = x - z , \qquad c = y - x .$$
From year to year each share is multiplied by one plus $h$ times the points, where $0 < h < 1$:
$$x \mapsto x\,(1 + ha), \qquad y \mapsto y\,(1 + hb), \qquad z \mapsto z\,(1 + hc) .$$

:::piece game
:::

*Each corner of the triangle is a population of one kind only, and the cross is the population with equal shares. Pull the point, and let the years go by.*

:::try shares
Check that the new shares have the sum $1$ again. Which populations with all three kinds stay as they are?
+++ Ours
The sum of the new shares is $1 + h(xa + yb + zc)$, and $xz - xy + yx - yz + zy - zx = 0$. So it stays $1$. If all three shares are positive, nothing changes exactly when $a = b = c = 0$, that is, when $x = y = z = \frac13$.
:::

Is this balance one that lasts? In the picture the point goes round the centre, a little farther out with each round. It seems that it comes nearer and nearer to the border, where a kind is missing. Is it so for every beginning with all three kinds, except the balance itself, and for every $h$ between $0$ and $1$? Or does the point stop moving outwards after a very long time?

We could calculate the eigenvalues. But they speak only about what is near the centre. We are looking for something that speaks about the whole triangle: a *height* that changes in one direction only.

:::try product
Show that the product $xyz$ becomes smaller in every year, unless the population is in balance or one kind is missing.
+++ A hint
By which number is it multiplied?
+++ Another hint
What is $a + b + c$? And what do you know about the product of three positive numbers whose sum is $3$?
+++ Ours
The product is multiplied by $(1 + ha)(1 + hb)(1 + hc)$. These three numbers are positive, since $a, b, c$ are at least $-1$ and $h < 1$. Their sum is $3 + h(a + b + c) = 3$, since $z - y + x - z + y - x = 0$. The product of three positive numbers is at most the third power of [their mean](A:ana.ineq.amgm), here $1$, and it is $1$ only if all three are equal. Then $a = b = c = 0$, and this is the balance.
:::

One line, and it decides about all beginnings. The product $xyz$ is like a hill whose top is the balance, and for every population with all three kinds that is not in balance the next year leads downhill. On the border the product is $0$ and stays $0$.

:::try border
Could the product stop falling at some positive number? Show that it cannot: $xyz$ tends to $0$ for every beginning other than the balance with all three kinds present. So the population comes as near as you like to the border, where one kind is missing. (This says that the smallest share tends to $0$. It does not say which kind has the smallest share, or whether this changes.)
+++ A hint
Suppose that the product tends to a number $m > 0$. The places of the walk have a point $q$ to which they come near again and again. What happens to $q$ in one year?
+++ Ours
Begin with all three kinds present, and not in balance. No kind ever vanishes, since each share is multiplied by a positive number. So the product stays positive and falls, and it tends to some $m \ge 0$. Suppose $m > 0$. The triangle with its border is compact, so some of the places, in years $n_1 < n_2 < \dots$, tend to a point $q$. The product at $q$ is $m$, so all kinds are present in $q$. And $q$ is not the balance: there the product has its largest value $\frac1{27}$, and the walk began with less and went down. So one year after $q$ the product is smaller than $m$. But by continuity the places in the years $n_1 + 1, n_2 + 1, \dots$ tend to the point one year after $q$, and there the product must be $m$ as well. This is a contradiction.
:::

So in this model rock, paper and scissors do not live in peace. Yet in nature there are such populations. What could help them?

Let a win count $w \ge 1$ points, and a loss still minus one. Then $a = wz - y$, $b = wx - z$ and $c = wy - x$. Now the mean is $xa + yb + zc = (w - 1)(xy + yz + zx)$. For $w > 1$ it is positive as soon as two kinds are present, and one has to divide the new shares by one plus $h$ times this mean, so that their sum is $1$.

:::piece help
:::

*Take a win of* $2$ *points, and try small and large* $h$*.*

:::try small
Let $x = \frac13 + d_1$, $y = \frac13 + d_2$, $z = \frac13 + d_3$ with small numbers $d$, whose sum is $0$. What do they become in one year, if one keeps only the terms with a single $d$?
+++ A hint
How large is $xy + yz + zx$? Its change contains no term with a single $d$.
+++ Ours
$xy + yz + zx = \frac13 + \frac23(d_1 + d_2 + d_3) + \dots = \frac13 + \dots$, where the dots are products of two $d$. So the mean is $\frac{w - 1}3$ as in the balance, up to such products. The points of the first kind are $wz - y = \frac{w - 1}3 + wd_3 - d_2$. So the new first share is
$$\frac{\left(\frac13 + d_1\right)\left(1 + h\frac{w - 1}3 + h(wd_3 - d_2)\right)}{1 + h\frac{w - 1}3} = \frac13 + d_1 + k\,(wd_3 - d_2) + \dots$$
with $k = \dfrac h{3 + h(w - 1)}$. So $d_1$ becomes $d_1 + k(wd_3 - d_2)$, and the others follow in a ring: $d_2 + k(wd_1 - d_3)$ and $d_3 + k(wd_2 - d_1)$.
:::

:::try help
By which number does this linear step multiply the sum of the squares $d_1^2 + d_2^2 + d_3^2$? If $w = 2$: for which $h$ does this calculation show that the balance pulls, and for which $h$ that it pushes?
+++ A hint
From $d_1 + d_2 + d_3 = 0$ it follows that $d_1d_2 + d_2d_3 + d_3d_1 = -\frac12(d_1^2 + d_2^2 + d_3^2)$.
+++ Ours
Let $s = d_1^2 + d_2^2 + d_3^2$. The new sum of squares is
$$s + 2k\,(w - 1)(d_1d_2 + d_2d_3 + d_3d_1) + k^2\bigl(w^2s + s - 2w(d_1d_2 + d_2d_3 + d_3d_1)\bigr) ,$$
and with the hint this is $s\,\bigl(1 - k(w - 1) + k^2(w^2 + w + 1)\bigr)$. The bracket is smaller than $1$ if $k(w^2 + w + 1) < w - 1$.

For $w = 2$ this means $7k < 1$, that is $7h < 3 + h$, so $h < \frac12$. Then all that begins near the balance comes in. If $h > \frac12$, the balance pushes. For $h = \frac12$ the linear step keeps the size exactly, and says nothing about the true one. For $w = 1$ the bracket is $1 + 3k^2$ and always larger than $1$, as we knew.
:::

So for $w = 2$ the same balance pulls if $h$ is less than one half, and pushes if $h$ is more. Two things decide: how much a win is worth, and how fast one reacts. *Who reacts too strongly goes beyond the goal.* Near the balance each reaction has a part that points towards the balance, and a part across it, round the centre. If $h$ is too large, the part across wins, and the distance grows.

And if the change does not come year by year, but flows? Let a win count $1$ again. In one step the share $x$ changes by $hx(z - y)$. If we take $h$ for the length of the step in time, this is the speed $x(z - y)$ times the time. This suggests a law for the derivatives in time:
$$x' = x\,(z - y) , \qquad y' = y\,(x - z) , \qquad z' = z\,(y - x) .$$

:::try flow
What happens to $xyz$ in time? Can the point come to the balance, or to the border?
+++ Ours
$(xyz)' = xyz\,\bigl((z - y) + (x - z) + (y - x)\bigr) = 0$. The product does not change at all. So the motion stays on a curve $xyz = \text{const}$. If one begins in the balance, one rests, and if one begins on the border, the product is $0$ for ever.

Let the constant lie between $0$ and $\frac1{27}$. On a straight way from the centre to the border the shares are $\frac13 + td_1$, $\frac13 + td_2$, $\frac13 + td_3$ with $d_1 + d_2 + d_3 = 0$. The logarithm of the product has the derivative $\sum\frac{d_i}{\frac13 + td_i}$ in $t$. This is $3(d_1 + d_2 + d_3) = 0$ at the centre, and its own derivative $-\sum\frac{d_i^2}{(\frac13 + td_i)^2}$ is negative. So on each of these ways the product falls all the time, from $\frac1{27}$ to $0$, and takes the value exactly once, with a slope that is not $0$. So in each direction from the centre there is one point with this value. As the slope is not $0$, its distance from the centre depends smoothly on the direction, by the [theorem on implicit functions](A:ana.contract.implicit-plane). So these points form one smooth closed curve round the centre, and its length is finite. One comes neither to the balance nor to the border. Nothing rests on the curve, since only the centre rests inside the triangle. So the speed is never smaller than some positive number, and one cannot turn back without resting. So one runs round the curve in a finite time and comes back, again and again.
:::

Neither in nor out! For a motion $x' = f(x)$, where $f$ has continuous derivatives, the *real parts* of the eigenvalues of the derivative of $f$ take the place of the absolute values, and $0$ takes the place of $1$. For if one looks at a linear motion $v' = Av$ once in each unit of time, one sees a linear step. [Its eigenvalues are the numbers $e^\lambda$](A:top.fixed.flow-by-steps), where $\lambda$ runs through the eigenvalues of $A$, and their absolute values are $e^{\text{Re}\,\lambda}$. For the true motion near the point this needs a proof. If all real parts are negative, [everything near comes in](A:ana.ode.linearise). If one is positive, [the point is not stable](A:top.fixed.equilibrium): some points as near as you like get at least a certain distance away. Here the linear part carries $(d_1, d_2, d_3)$ to $\frac13(d_3 - d_2,\ d_1 - d_3,\ d_2 - d_1)$. For $d_1 + d_2 + d_3 = 0$, twice this is $-\frac13$ times the beginning. So the eigenvalues at the balance are $\pm\frac i{\sqrt3}$, and both real parts are $0$. The linear part says nothing, and it has a good reason: it cannot know whether the product stays the same or falls by a hair's breadth in each round. The height knows.

:::law A height that cannot rise
In the space $\mathbb R^d$, for example in the plane, let $p$ be a point that stays put under a continuous step or a flow, and let $V$ be a continuous function near $p$ that is $0$ at $p$ and positive at all other points near $p$. If $V$ never becomes larger along the motion, then [everything that starts near enough to $p$ stays near $p$](A:top.fixed.watching). If moreover $V$ becomes smaller at each step, except at $p$, then everything near enough to $p$ tends to $p$. (For a flow $x' = f(x)$ let $f$ and $V$ have continuous derivatives. The second part then asks that its [derivative along the motion](A:ana.plane-flows.lyapunov) is negative except at $p$.)
:::

The product $xyz$ was a hill. Turned over, it is a valley: $V = \frac1{27} - xyz$ is $0$ at the balance and positive at all other populations, again by the inequality of the means. In the flow $V$ stays the same, so what is near stays near. Year by year, with a win of $1$, it rises for every population with all three kinds that is not in balance, and one goes away. The Russian mathematician Alexander Lyapunov wrote down such theorems in 1892, and $V$ is called a *Lyapunov function*. That what is near stays near is called *stability*.

:::read R:dev.top.fixed.watching.water-in-a-bowl | How does one see that a motion dies out without solving it?
More heights, and what to do if a height does not fall everywhere.
:::

:::found
If the largest factor has exactly the absolute value $1$, or in a flow the real part $0$, the linear part cannot decide. A quantity that never rises, and that is lower at the point than everywhere near it, can. And where it is known on the whole place, it speaks about the whole place.
:::

# How near is near?
@ What does the number not tell?

Everything near comes in. But how near is that? A thousandth, or a mile?

:::try reach
Let $K > 0$ and take the step $x \mapsto \frac x2 + Kx^2$. The number $0$ stays put and has the multiplier $\frac12$. Which positive starts come in to $0$?
+++ A hint
Is there another point that stays put?
+++ Ours
$\frac x2 + Kx^2 = x$ gives $x = 0$ or $x = \frac1{2K}$. For $0 < x < \frac1{2K}$ we have $Kx < \frac12$, so the new number is positive and smaller than $x$. The numbers fall and tend to a point that stays put, and this can only be $0$. For $x > \frac1{2K}$ they rise, and they do not come back.

So $0$ pulls every positive start below $\frac1{2K}$. For $K = 1$ this is one half, and for $K = 1000$ it is one two-thousandth. The multiplier is $\frac12$ in all cases.
:::

The number at the point does not know its reach. And here, among the positive starts, the border of the reach is itself a point that stays put, one that pushes, with the multiplier $\frac32$. The number does not know either whether one who has been pushed away will come back: in the step $2 - \frac1x$ those who start a little below $1$ first go away from it, all round the circle, and in the end come in from the other side.

And good names? Near a point whose multiplier is not $0$ and lies inside or outside of the circle of radius $1$ they exist, for every function that is differentiable in the complex sense. *On* the circle a question arises that has occupied mathematics for more than a century.

Take the complex plane and the step
$$z \;\mapsto\; \lambda z + z^2 , \qquad |\lambda| = 1 .$$
Without the square it would be a turn round $0$, by an angle $\alpha$ that we measure in full turns. Is it a turn in better names, like the step $a - \frac1x$ was?

:::piece disc
:::

*Choose the angle, and how far from* $0$ *one begins. The picture shows the places that fit into it, from at most two thousand steps. It stops if the walk gets more than* $2$ *away from* $0$*.*

From there each step leads farther out: if $|z| > 2$, then $|\lambda z + z^2| \ge |z|\,(|z| - 1) > |z|$.

:::try petals
Take $\alpha = \frac13$, then $\alpha = 0.618\dots$ What do you see?
+++ Ours
With a third of a turn one leaps between three arms. From the distance $0.20$ the arms seem to lead towards $0$, very slowly: after $300$ steps one is about $0.0975$ away, and after $2000$ steps still about $0.048$. From $0.41$ one is more than $2$ away after $17$ steps. (What happens in the end the picture does not prove.) Near $0$ each step still turns by about a third. In the picture one sees three arms and no closed curve. That there are really no good names here is shown in the next task.

With the golden number the places of a walk lie on a closed curve around $0$, for each start that is not too far out. Close to $0$ it is nearly a circle, and farther out it becomes more and more ragged. It looks as if one had bent the circles of a turn.
:::

:::try third
Show that for $\alpha = \frac pq$, a fraction, no good names exist: there is no change of names $h$ near $0$, one-to-one and with $h(0) = 0$, that turns the step into the turn by $\alpha$.
+++ A hint
What does the turn do after $q$ steps? What would the step $f(z) = \lambda z + z^2$ have to do?
+++ Another hint
Which degree has the polynomial that describes $q$ steps?
+++ Ours
After $q$ turns by $\frac pq$ everything is back. So with good names $q$ steps of $f$ would bring back every point near $0$: we would have $f^q(z) = z$ for infinitely many $z$. But $f$ is a polynomial of degree $2$, two steps have the degree $4$, and $q$ steps have the degree $2^q$. The equation $f^q(z) = z$ has at most $2^q$ solutions. This is a contradiction.
:::

And if $\alpha$ is not a fraction? Then no place other than $0$ ever returns exactly under the turn. But if a fraction $\frac pq$ comes *very* near to $\alpha$, so near that $q\alpha - p$ is small, then $q$ turns are nearly nothing: $\lambda^q$ is nearly $1$. This is in the way at the calculation of good names. Look for a power series $H$ with $H(\lambda z) = \lambda H(z) + H(z)^2$, which leads from the good names back to the numbers. If one compares what stands before $z^{q + 1}$ on both sides, one has to divide by $\lambda(\lambda^q - 1)$, which is nearly $0$. So everything depends on how well fractions can approximate the number $\alpha$. In 1942 Carl Ludwig Siegel showed that [good names exist](A:ana.conformal.siegel) if no fraction $\frac pq$ comes nearer to $\alpha$ than some positive number divided by a fixed power of $q$. Nearly all numbers are of this kind.

And which number is of this kind? You have met one.

:::try golden
Show that $|q\varphi - p| \ge \frac1{4q}$ for all whole numbers $p$ and $q$ with $q \ge 1$. So the golden number satisfies Siegel's condition.
+++ A hint
$(p - q\varphi)\left(p + \frac q\varphi\right)$ is a whole number.
+++ Another hint
If $|q\varphi - p| \ge 1$, there is nothing to show. How large can $p + \frac q\varphi$ be otherwise?
+++ Ours
Since $\varphi - \frac1\varphi = 1$, the product is $p^2 - pq - q^2$, a whole number. It is not $0$, because neither factor is: $\varphi$ is irrational. So its size is at least $1$.

Suppose $|p - q\varphi| < 1$. Then $0 < p < q\varphi + 1$, and so $0 < p + \frac q\varphi < q\left(\varphi + \frac1\varphi\right) + 1 = q\sqrt5 + 1 < 4q$. Hence $|p - q\varphi| \ge \frac1{4q}$.
:::

The golden number, to which the calculator came in and by which the tangle of friends was untied, is the same one that guards the turning here. Here the good names and the way back $H$ are to be differentiable in the complex sense. If $\alpha$ is irrational and there are such names, one can choose them with $H'(0) = 1$. Then $H$ is determined, since the comparison of the powers of $z$ gives one coefficient after the other. Take the largest open disc round $0$ in which $H$ exists and is one-to-one. The places $H(z)$ for the $z$ in this disc form a region round $0$ in which the step is a turn. It is called a *Siegel disc*.

Is Siegel's condition the exact border? No. Alexander Brjuno and Helmut Rüssmann found a weaker one in the 1960s, which is enough too. In the early 1990s Jean-Christophe Yoccoz proved that for the steps $\lambda z + z^2$ one cannot do with less: if the angle does not satisfy Brjuno's condition, there is no disc. Adrien Douady had conjectured in the 1980s that this is so for all polynomials of degree at least $2$. In October 2026 [Dzmitry Dudko, Yusheng Luo and Runze Zhang](https://arxiv.org/abs/2610.37468) announced a proof, together with work by [Xavier Buff, Arnaud Chéritat and Pascale Roesch](https://arxiv.org/abs/2606.24833).

:::read R:dev.top.hyperbolic-dynamics.hartman.four-is-two-squared | When is a map, up to new names for the points, the same as its linear part?
In more dimensions good names can be lost already away from the circle, if one factor is a product of others. If the step has continuous derivatives and no factor is $0$ or has the absolute value $1$, names that are only continuous survive.
:::

:::found
The multiplier says what happens near, but not how near. On the border, where it has the absolute value $1$, even the kind of number that the angle is can decide.
:::

# Alone
@ Which step, which names, which height?

Four problems. In each of them something stays put. Nobody says what.

:::try root
Your calculator has only the keys for the four kinds of arithmetic and the square root. Find the cube root of $5$ with it, and then the fifth root. Begin with $1$. How many rounds do you need for ten digits after the point?
+++ A hint
$x^3 = 5$ means $x^4 = 5x$.
+++ Another hint
For the fifth root look for a power of $2$ which is one more than a multiple of $5$. What has this to do with folding?
+++ Ours
From $x^4 = 5x$ we get $x = \sqrt{\sqrt{5x}}$. So multiply by $5$ and press the square root twice, again and again. The derivative of $(5x)^{1/4}$ at the cube root $r$ is $\frac14\cdot\frac{(5r)^{1/4}}r = \frac14$. So near $r$ the error is nearly quartered in each round. As $4^{17}$ is about $1.7\cdot10^{10}$, one expects about $17$ rounds for ten digits. From $1$ the round $17$ still gives $1.7099759466$ and the round $18$ gives the right $1.7099759467$, if the calculator keeps a few digits more than it shows. (The number $0$ stays put too, so do not begin there.)

For the fifth root use $x^{16} = x\cdot x^{15} = 125x$: multiply by $125$ and press the root four times. The multiplier is $\frac1{16}$, and from $1$ nine rounds are enough. The result is $1.3797296615$.

This *is* the folding of paper. Write $x = 5^t$. For $t$ the error is divided by $4$ or by $16$ exactly, from any positive start. Then the first round makes $\frac{t + 1}4$ of $t$, which is the two folds that lead to one third, and the second one makes $\frac{t + 3}{16}$ of it, the folds $R, R, L, L$ that lead to one fifth.
:::

:::try triangle
A circle touches the three sides of a triangle from the inside. The three points where it touches are the corners of a new triangle. Do the same with the new one, and so on. What becomes of the form?
+++ A hint
Forget the sides and look at the angles. Two tangents from a corner to a circle are equally long.
+++ Ours
Let $\alpha$ be the angle at the corner $A$ of the old triangle. The two points of contact on the sides through $A$ and the corner $A$ form a triangle with two equal sides, so the angles at the points of contact are $90° - \frac\alpha2$. At the point of contact on the side $AB$ the three angles make $180°$ together: $\left(90° - \frac\alpha2\right)$, the new angle, and $\left(90° - \frac\beta2\right)$. So the new angle there is $\frac{\alpha + \beta}2 = 90° - \frac\gamma2$.

So each new angle comes from one old angle $\gamma$ by the step $\gamma \mapsto 90° - \frac\gamma2$. The angle $60°$ stays put, and the error is multiplied by $-\frac12$ exactly. All three angles tend to $60°$. The triangle becomes equilateral, whatever it was, and in each step the largest angle becomes the smallest one.
:::

:::try backwards
Let $I_n = \displaystyle\int_0^1 x^n e^{x - 1}\,dx$. Integration by parts gives $I_n = 1 - n\,I_{n - 1}$, and $I_0 = 1 - \frac1e = 0.632120558\dots$ Try to calculate $I_{20}$ with a pocket calculator. Then find a better way.
+++ A hint
Follow an error in $I_0$. By how much is it multiplied until $I_{20}$?
+++ Another hint
In which direction would it become smaller?
+++ Ours
If $I_0$ is wrong by $e$, then $I_1$ is wrong by $-e$, $I_2$ by $2e$, $I_3$ by $-6e$, and $I_{20}$ by $20!\,e$. This is more than $2\cdot10^{18}$ times as much. A calculator with ten digits does not survive it. All $I_n$ lie between $0$ and $\frac1{n + 1}$, as $e^{x - 1} \le 1$, but such a calculator soon shows enormous numbers. (With forty digits one would still get through to $I_{20}$.)

Backwards the rule is $I_{n - 1} = \frac{1 - I_n}n$, and an error is divided by $n$. So begin far out with a crude guess, say $I_{30} = 0$. It is wrong by at most $\frac1{31}$. Going down to $20$, the error is divided by $30\cdot29\cdots21$, which is more than $10^{14}$. So the crude beginning does less than $3\cdot10^{-16}$ of harm. What is rounded on the way is divided too. If the calculator keeps a few digits more than it shows, one gets $I_{20} = 0.0455448840758\dots$

The part of the error that pushes when one goes forwards pulls when one goes backwards. So calculate it from the future.
:::

:::try means
From two positive numbers $x \ge y$ make two new ones, their mean $\frac{x + y}2$ and the root $\sqrt{xy}$, and go on with them. Which pairs stay put? What happens near such a pair, and how fast?
+++ A hint
There is a whole ray of pairs that stay put. So none of them can pull everything near it. What does the difference of the two numbers do?
+++ Ours
All pairs $(m, m)$ with $m > 0$ stay put, and no others: $\frac{x + y}2 = x$ already gives $x = y$. So near each such pair there are others that do not move at all.

The new difference is
$$\frac{x + y}2 - \sqrt{xy} = \frac{(\sqrt x - \sqrt y)^2}2 = \frac{(x - y)^2}{2\,(\sqrt x + \sqrt y)^2} .$$
The denominator is at least $8y$, since $x \ge y$. And $y$ only grows, because $\sqrt{xy} \ge y$. So the difference $d$ becomes at most $\frac{d^2}{8y_0}$ with the first $y_0$, and also at most $\frac d2$, since $\frac{x + y}2 - \sqrt{xy} \le \frac{x + y}2 - y$. As $x$ falls and $y$ grows, both tend to one number $m$ between them, the *arithmetic-geometric mean*. So in the end the new difference is nearly $\frac{d^2}{8m}$, and the number of right digits is about doubled in each step.

So along the ray of the pairs that stay put the factor is $1$, and across it is $0$. One comes in to the ray very fast. To *which* of its points one comes, the factors do not say.
:::

## What nobody knows

Henri Poincaré asked in the 1880s about motions in the plane whose law is a polynomial, $x' = P(x, y)$, $y' = Q(x, y)$, with a resting point round which the linear part only turns. Do all motions near it run round closed curves, as the lizards of the flow do, or do they wind in or out, by a hair's breadth in each round? There are infinitely many conditions, one after another. For the polynomials up to a fixed degree finitely many of them are enough, but nobody knows in general how many. For polynomials of degree $2$ the answer has been known since the work of Henri Dulac in 1908. For degree $3$ [the list of all cases is still not complete](https://arxiv.org/abs/2409.01751).

And for steps that are quotients of polynomials, of degree at least $2$, nobody has proved so far in general that Brjuno's condition is necessary for a disc.

:::answer 3
A last time. **What happens near a point that stays put?**
:::

:::ours
Look at the error, not at the place. Near a point that stays put, a step that has a derivative treats a small error nearly like a linear map does. So one splits the error, where this is possible, into parts that only shrink or grow and turn, and each part has its factor, which no change of names with a derivative that can be undone can alter.

If all factors are smaller than $1$ in absolute value, everything near comes in. If the step is linear and splits exactly into its parts, as the walk of the friends does, one sees in the end the face of the slowest part, if it was there at all: the tangle becomes a slanted pentagon. If all are larger, everything near except the point itself has to leave. If the step has continuous derivatives, some factors are smaller and some larger, and none is $0$ or on the border, then those whose whole way stays near form a curve or a surface, or something like it in more dimensions, and they come in. A computer that rounds can easily lose them, unless one finds a step in which the part that grows does not occur, as in Muller's row. Calculating backwards helps where the error that matters becomes smaller in this direction, as with the integrals.

If the largest factor has exactly the absolute value $1$, the linear part is silent. Then one needs something else: names in which the step becomes a shift or a turn, a height that never rises, or the kind of number that the angle is.

And how far the near reaches, no factor says.
:::
