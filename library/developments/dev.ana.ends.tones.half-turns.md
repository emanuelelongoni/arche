---
id: dev.ana.ends.tones.half-turns
title: Which tones does an uneven string have?
status: draft
commission: the reading "which-tones" of the inquiry "two-ends" in docs/proposals/levels, written in the lane "c5" of issue 1645
checks: dev.ana.ends.tones.half-turns/checks/
mathematics: dev.ana.ends.tones.half-turns/mathematics.yaml
assumes: []
---

Shake a long rope at one end, slowly at first and then faster. For most rhythms nothing much happens. At one rhythm it swings in one large belly. Then, clearly faster, it swings in two bellies with a still point between them, and then in three.

On an even string these rhythms are as $1$ to $2$ to $3$. Now take a rope that hangs from the ceiling and is tied to the floor with a pull of [a seventh of its weight][^rope]. Its rhythms are as $1$ to $2.019$ to $3.034$ to $4.048$. The simple numbers are gone. And yet the bellies are still counted $1, 2, 3, 4$.

[^rope]: With length $1$, weight $1$ and mass $1$, and with $x$ for the height, the pull at $x$ is $p(x) = \frac17 + x$. This is the rope from [What does a push at one place do everywhere?](/read/dev.ana.ends.green.two-places)

:::write guess line
Suppose that the pull and the thickness of a rope change along it in any wild way. Could it have two different shapes for the same rhythm? Could a number of bellies be left out?
:::

## Shoot and miss

If the rope swings as $u(x)\cos\omega t$, each piece of it has the acceleration $-\omega^2u$ times the cosine. Let $w(x)$ be [its mass per length][^mass] and $p(x)$ the pull. Mass times acceleration is the force $(pu')'$, so

$$-(pu')' = \lambda wu, \qquad \lambda = \omega^2 .$$

:::aloud
$\lambda = \omega^2$ | lambda is omega squared
:::

[^mass]: The function $w$ is continuous and positive. For the hanging rope $w = 1$. The weight of the rope is in $p$ already.

The number $\lambda$ is called a *tone* if there is a shape $u \ne 0$ that satisfies this and fits both ends. How does one find the tones? By trying. Choose a number $\lambda$. Start at the lower end with $u = 0$ and some slope, and follow the equation upwards. It leaves no choice. A steeper start gives a multiple of the same shape. And then see [where you arrive][^miss].

[^miss]: ![miss]
  Five shots for the hanging rope, which lies here on its side. For $\lambda = 2$, $12$ and $30$ the shot misses the right end. For $\lambda = 5.03$ and for $\lambda = 20.52$ it hits.

:::pause
Do it for an even string, $p = w = 1$, on the interval $[0, 1]$. Which $\lambda > 0$ hit the right end? And what about $\lambda \le 0$?
+++
For $\lambda = \omega^2 > 0$ the shot is a multiple of $\sin\omega x$. It hits if $\sin\omega = 0$, so for $\omega = \pi, 2\pi, 3\pi, \dots$ The shape $\sin n\pi x$ has $n$ bellies. For $\lambda = 0$ the shot is a multiple of $x$. For $\lambda < 0$ the shape bends away from the line at rest, for $u''$ has the sign of $u$. So it never comes back.
:::

For the rope one shoots with a computer. The first hits are $5.035$, $20.519$, $46.346$ and $82.509$, and [their roots][^roots] have the ratios from the beginning. But a table of hits proves nothing about the next one. Between two hits, have we missed one? Does the list ever stop?

[^roots]: The tone is $\lambda = \omega^2$. What one hears is the frequency, $\omega$ divided by $2\pi$.

::drills shoot

## A quantity that only grows

Let $\lambda$ grow and watch the arrival. The value $u$ at the right end goes down through $0$, then up through $0$, and so on. It goes to and fro, and one learns little from it. We should like to have a quantity that only grows.

Do not look at the value alone. Look at the value *and* the slope, better at $pu'$ and $u$ together, as [a point in the plane][^plane]. When $x$ runs along the rope, the point $(pu', u)$ moves. It never comes to $(0, 0)$, for a solution with value $0$ and slope $0$ at one place is $0$ everywhere. So it has an angle $\theta(x)$, measured from the first axis:

$$pu' = r\cos\theta, \qquad u = r\sin\theta \qquad (r > 0) .$$

:::aloud
$\theta(x)$ | theta of x
$r\cos\theta$ | r times the cosine of theta
:::

[^plane]: ![plane]
  The path of $(pu', u)$ for the second tone of the rope. It starts on the axis on the right and ends there, after two half turns. On the axis $u = 0$.

Now the ends are easy to read. The value $u$ is $0$ exactly if $\theta$ is a multiple of $\pi$. The rope starts with $\theta = 0$, and $\lambda$ is a tone exactly if at the other end $\theta$ is again a multiple of $\pi$.

How does the angle move? We take a general equation, [with a term $qu$][^q] that may push back or pull out:

$$-(pu')' + qu = \lambda wu .$$

[^q]: Here $p > 0$ has a continuous derivative, $q$ is any real continuous function, and $w > 0$ is continuous, on an interval $[a, b]$.

:::pause
For a moving point $(X, Y)$ the angle changes with the speed $\dfrac{XY' - YX'}{X^2 + Y^2}$. Put in $X = pu'$ and $Y = u$, and use the equation.
+++
$Y' = u' = \frac{r\cos\theta}p$ and $X' = (pu')' = (q - \lambda w)u = (q - \lambda w)\,r\sin\theta$. So

$$\theta' = \frac{\cos^2\theta}p + (\lambda w - q)\sin^2\theta .$$
:::

The length $r$ has disappeared. The angle has an equation of its own:

$$\theta' = \frac{\cos^2\theta}p + (\lambda w - q)\sin^2\theta . \qquad (*)$$

Everything about the tones can be read from it. We need two facts.

## Two facts about the angle

*First fact. The angle passes each multiple of $\pi$ at most once, and upwards.* For where $\theta = k\pi$, the sine is $0$ and the square of the cosine is $1$. So $\theta' = \frac1p > 0$. The angle goes up there, whatever $q$ and $\lambda$ are. And once it is above $k\pi$ it cannot come back, for it would have to pass $k\pi$ downwards.

:::pause
A shot starts with $\theta = 0$, and at the right end $\theta = 3.5\,\pi$. How many still points has it on the way? And if $\theta = 3\pi$ at the right end?
+++
Three: the angle must pass $\pi$, $2\pi$ and $3\pi$, each exactly once. In the second case only $\pi$ and $2\pi$ are passed on the way. The third zero is the end itself. So there are two still points between the ends, and three bellies.
:::

So the angle counts the zeros, and no zero is counted twice. [Between the multiples of $\pi$][^back] the angle may turn back if it likes.

[^back]: In the middle between two multiples of $\pi$ we have $\theta' = \lambda w - q$, and this may be negative.

*Second fact. If $\lambda$ grows, the angle at the right end grows.* It looks clear, for the right side of $(*)$ grows with $\lambda$. But there is a catch: when one angle is ahead, the two are at different places, and there the one behind may be the faster one. Could it catch up?

:::pause
Let $\lambda < \mu$, and let $\delta$ be the angle for $\mu$ minus the angle for $\lambda$. Both start at the same angle. Suppose that they are equal at some place. Which one is ahead right after it, if $\sin\theta \ne 0$ there?
+++
At a place where they are equal, $\delta' = (\mu - \lambda)\,w\sin^2\theta > 0$. So the one for $\mu$ gets ahead. It can never be overtaken, for at the first place where they are equal again $\delta$ would have to fall to $0$, and $\delta' \le 0$ there.
:::

This is the idea. One gap is left: the case $\sin\theta = 0$, and that is just how we start. The following calculation has no gaps. Subtract the two equations $(*)$. The change that comes from the angle is $\delta$ times [a continuous function $m$][^m], and the rest comes from $\lambda$. With $\theta$ for the angle that belongs to $\mu$,

$$\delta' = m\,\delta + (\mu - \lambda)\,w\sin^2\theta .$$

[^m]: Write the right side of $(*)$ as $F(x, \theta)$. Then $m$ is the difference of its values at the two angles, divided by $\delta$, and it is the slope of $F$ in $\theta$ where $\delta = 0$.

Let $M' = m$. Then $\left(e^{-M}\delta\right)' = e^{-M}(\mu - \lambda)\,w\sin^2\theta$. This is never negative, and it is $0$ only at the zeros of $u$, which [lie apart][^apart]. So $e^{-M}\delta$ starts at $0$ and grows strictly. At the right end $\delta > 0$. If $\mu$ comes close to $\lambda$, this also shows that $\delta$ [becomes small][^small]. So the angle at the end is a continuous function of $\lambda$.

[^apart]: By the first fact there is only one zero for each multiple of $\pi$, and on the whole interval only finitely many multiples are passed.

[^small]: For $\lambda$ and $\mu$ in a bounded interval $|m|$ has a common bound, so $\delta$ at the end is at most a fixed number times $\mu - \lambda$.

::drills angle

## One tone for each half turn

Now let $\lambda$ run through all real numbers and watch [the angle at the right end][^arrival]. It grows without a jump. How low does it begin, and how high does it get?

[^arrival]: ![arrival]
  The angle at the upper end of the hanging rope, in half turns, for $\lambda$ from $-10$ to $60$. Each time it reaches a whole number, there is a tone.

If $\lambda$ is large, then $\lambda w - q$ is large. In $(*)$ the angle then runs quickly wherever the sine is not small, and where the sine is small it still goes on with a speed of nearly $\frac1p$. So it makes [as many half turns as one likes][^high]. If $\lambda$ is far below $0$, the angle is pushed back as soon as it gets a little above $0$. So it ends [as close to $0$ as one likes][^low], but above it, by the first fact.

[^high]: If $p \le P$ and $\lambda w - q \ge \Lambda > 0$, then $\theta' \ge \frac{\cos^2\theta}P + \Lambda\sin^2\theta$. An even string with these numbers needs the length $\pi\sqrt{P/\Lambda}$ for a half turn. So ours needs at most this, and it tends to $0$.

[^low]: Let $\varepsilon > 0$ be small. If $\varepsilon \le \theta \le \pi - \varepsilon$, then $\theta' \le \frac1p + (\lambda w - q)\sin^2\varepsilon$, and this is as far below $0$ as one likes. So $\theta$ cannot rise above $\varepsilon$.

So the angle at the end takes each value above $0$ exactly once. In particular it takes $\pi$ once, and $2\pi$ once, and $3\pi$ once. These are the tones. And when it is $n\pi$, exactly $n - 1$ multiples of $\pi$ were passed on the way.

This was for two held ends. Any [real condition][^conditions] $\alpha u + \beta u' = 0$ at an end only fixes a line in the plane, and the angle has to start or to end on it. So nothing changes, except where one starts and where one arrives.

[^conditions]: With $\alpha, \beta$ not both $0$. Then the angle starts at a value $\theta_a$ with $0 \le \theta_a < \pi$ and has to end at $\theta_b + (n - 1)\pi$ with $0 < \theta_b \le \pi$. On the way it passes $\pi, \dots, (n - 1)\pi$. [All steps](/atom/ana.ends.tones).

:::atom ana.ends.tones | The tones and their still points
(Sturm) Let one condition of this kind hold at each end. The tones of $-(pu')' + qu = \lambda wu$ are real and form a sequence $\lambda_1 < \lambda_2 < \lambda_3 < \cdots$ that tends to $\infty$.

For $\lambda_n$ there is one real shape $u_n$, up to a factor. It has exactly $n - 1$ zeros between the ends.

For $n \ne m$ we have $\int_a^bw\,u_nu_m\,dx = 0$.
:::

One sentence there has not been shown yet: that the shapes for two tones are perpendicular, in the sense of this integral. It follows from [the formula of Lagrange][^lagrange]. And could a tone be a complex number? Try the same formula.

[^lagrange]: With $Lu = -(pu')' + qu$ it says $\int_a^b(v\,Lu - u\,Lv)\,dx = 0$ for all $u$ and $v$ that satisfy both conditions ([see here](/atom/ana.ends.identity)).

:::pause
Let $Lu = \lambda wu$ and $Lv = \mu wv$, both with the conditions. What does the formula say? Then take for $v$ the function $\bar u$ with the conjugate values.
+++
It says $(\lambda - \mu)\int wuv\,dx = 0$. For two different tones the integral must be $0$. The function $\bar u$ satisfies the same conditions, since they are real, and it belongs to $\bar\lambda$. So $(\lambda - \bar\lambda)\int w|u|^2\,dx = 0$. The integral is positive, so $\lambda = \bar\lambda$, and $\lambda$ is real.
:::

:::recall guess
No and no, as long as each end has a condition of its own. There is one shape for each tone, and each number of bellies occurs exactly once. For a held rope with $n$ bellies the angle makes exactly $n$ half turns.
:::

## What high tones know

The rope has the ratios $1 : 2.019 : 3.034 : 4.048$. Is there a rule for high tones? On a short piece, where $p$ and $w$ hardly change, a shot looks like the sine with the angle $\sqrt{\frac{\lambda w}p}\,x$. So on a piece of length $dx$ it gains about $\sqrt\lambda\,\sqrt{\frac wp}\,dx$. Together this should be $n\pi$ for the $n$-th tone.

Here $\sqrt{\frac pw}$ is [the speed of a short wave][^speed] at the place $x$. So the integral is a time, the time that the wave needs from one end to the other.

[^speed]: On an even string every shape travels with this speed. It is stated here for the picture only. The theorem below does not use it.

:::atom ana.ends.far-tones | High tones know only a time
Let $\tau = \displaystyle\int_a^b\sqrt{\frac{w(x)}{p(x)}}\,dx$. Then $\dfrac{\sqrt{\lambda_n}}n$ tends to $\dfrac\pi\tau$.
:::

To prove it, [cut the string into pieces][^pieces] and compare each piece with two even strings, one a little faster and one a little slower. On each piece the error is at most one half turn, however large $\lambda$ is. For large $\lambda$ a fixed number of half turns does not count.

[^pieces]: On a piece of length $\ell$ replace $p$ by its largest value there, and $\lambda w - q$ by its smallest one. The angle gets slower. Exchange largest and smallest, and it gets faster. Finer pieces bring the two closer together. [The proof](/atom/ana.ends.far-tones.proof)

:::pause
Calculate $\tau$ for the rope, with $p = \frac17 + x$ and $w = 1$, and compare $\frac\pi\tau$ with $\sqrt{\lambda_1} = 2.2438$ and $\frac{\sqrt{\lambda_3}}3 = 2.2693$.
+++
$\tau = \int_0^1\frac{dx}{\sqrt{1/7 + x}} = 2\left(\sqrt{\tfrac87} - \sqrt{\tfrac17}\right) \approx 1.3822$, and $\frac\pi\tau \approx 2.2730$. Even the lowest tone is off by less than two in a hundred.
:::

So far up the scale, every string sounds nearly like an even one. Two quite different ropes with the same time $\tau$ have nearly the same ratio $\frac{\sqrt{\lambda_n}}n$ for large $n$.

## Where the count ends

The theorem asked for one condition at each end. Join the ends instead: a ring. On a ring of length $1$ we ask that $u(0) = u(1)$ and $u'(0) = u'(1)$. The equation $-u'' = 4\pi^2u$ has the shapes $\sin2\pi x$ and $\cos2\pi x$. *Two* shapes for one tone. There is no first point from which a shot must start with $u = 0$, and so nothing chooses between them.

And on [a square drum][^drum] with sides of length $\pi$, held at its rim, there are the shapes $\sin jx\,\sin ky$ for $j, k = 1, 2, 3, \dots$ The tone of this shape is $j^2 + k^2$. In order they are

$$2,\ 5,\ 5,\ 8,\ 10,\ 10,\ \dots$$

[^drum]: ![drum]
  The shape $\sin x\,\sin3y$. It is $0$ on two lines, and the drum has three pieces. The pale piece moves down when the other two move up.

The shape $\sin x\,\sin3y$ has three pieces. Its tone is $10$, and this stands in the fifth and in the sixth place, not in the third. In the plane there is no angle that turns from one end to the other, and still lines do not count the tones any more.

::drills far

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a tone, start at one end as you must, and see whether you arrive at the other end as you must.
- A value that goes to and fro says little. Look for a quantity that only grows. Here it is the angle of the point $(pu', u)$.
- The angle passes each multiple of $\pi$ once and upwards, so it counts still points. At the far end it grows with $\lambda$, so it counts tones. That is why the two counts agree.
- For high tones only the time counts that a short wave needs from one end to the other.
- The count needs a first point and a last point. On a ring and on a drum it fails.
:::

:::write proof proof | From memory
Let $u \ne 0$ satisfy $-(pu')' + qu = \lambda wu$, and let $pu' = r\cos\theta$ and $u = r\sin\theta$ with $r > 0$ and a differentiable $\theta$. Find the equation for $\theta'$. Conclude that for each whole number $k$ there is at most one place with $\theta = k\pi$.
+++ hint
Differentiate both formulas, and combine them so that $r'$ disappears. Then look at $\theta'$ where $\theta = k\pi$.
+++
We have $r'\cos\theta - r\theta'\sin\theta = (pu')' = (q - \lambda w)\,r\sin\theta$ and $r'\sin\theta + r\theta'\cos\theta = u' = \frac{r\cos\theta}p$. Multiply the second equation by $\cos\theta$, the first by $\sin\theta$, and subtract: $r\theta' = \frac{r\cos^2\theta}p + (\lambda w - q)\,r\sin^2\theta$. Divide by $r$. Where $\theta = k\pi$, this gives $\theta' = \frac1p > 0$. Suppose that there were two such places, and take two neighbouring ones. Right after the first one $\theta > k\pi$, and right before the second one $\theta < k\pi$. So $\theta = k\pi$ also somewhere between them, and they were not neighbours. (There are neighbouring ones, because around each such place there is an interval without another one.)
:::

## Problems

:::write beads proof | A string of beads
Let $A$ be a real symmetric matrix with $n$ rows. Its entries next to the diagonal, $a_{12}, a_{23}, \dots, a_{n - 1, n}$, are all different from $0$, and all entries further away from the diagonal are $0$. Show that $A$ has $n$ different eigenvalues.
+++ hint
Shoot: write down the first row of $Av = \lambda v$, then the second one. How many numbers are free?
+++
Let $Av = \lambda v$. The first row is $a_{11}v_1 + a_{12}v_2 = \lambda v_1$. As $a_{12} \ne 0$, it fixes $v_2$ if $v_1$ is given. The second row then fixes $v_3$, and so on up to $v_n$. So $v$ is fixed by $v_1$, and each eigenvalue has only one eigenvector up to a factor. A real symmetric matrix has a basis of eigenvectors ([why](/read/dev.lin.spectral.symmetric.tilted-ellipse)). So there must be $n$ different eigenvalues. The tones of a string without mass that carries $n$ equal beads come from such a matrix. The last row, which we did not use, is the condition at the far end.
:::

:::write tighter proof | A tighter string is higher
Two strings are held at both ends of $[a, b]$, have the same mass per length $w$, and have the pulls $p \le P$. No springs are attached, so $q = 0$. Show that the $n$-th tone of the second string is at least as high as the $n$-th tone of the first one. Then find two bounds for the lowest tone of the hanging rope, $p = \frac17 + x$ and $w = 1$ on $[0, 1]$.
+++ hint
Take the same $\lambda$ for both strings, and compare the angles as in the second fact.
+++
Let $\theta$ and $\Theta$ be the angles for $p$ and $P$ with the same $\lambda$, both $0$ at $a$, and $\delta = \theta - \Theta$. As before, $\delta' = m\delta + \left(\frac1p - \frac1P\right)\cos^2\Theta$ with a continuous $m$. The last term is not negative, so $e^{-M}\delta$ never falls, and $\theta(b) \ge \Theta(b)$. Take for $\lambda$ the $n$-th tone of the second string. Then $\Theta(b) = n\pi$, so $\theta(b) \ge n\pi$. As $\theta(b)$ grows with $\lambda$, the first string reaches $n\pi$ at this $\lambda$ or before. For the rope $\frac17 \le p \le \frac87$, and an even string with the pull $P$ has the lowest tone $P\pi^2$. So $\frac{\pi^2}7 \le \lambda_1 \le \frac{8\pi^2}7$, about $1.41$ and $11.28$. The true value is $5.03$.
:::
