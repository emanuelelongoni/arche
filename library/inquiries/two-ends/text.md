title: Held at both ends
question: What does a rope know of its two ends?
design: two-ends
needs: derivatives and integrals, integration by parts, that an equation of second order has exactly one solution with a given value and slope at one place, polar coordinates
colour: #704214
form: chapters

# A rope in the stairwell
@ What does a push at one place do somewhere else?

A rope hangs in a stairwell from the ceiling to the floor. Its lower end is tied down, and there it is pulled with a seventh of its own weight.

Push the rope sideways at one seventh of its height, and measure how far it gives way at three sevenths. Then exchange the two places. Push just as hard at three sevenths and measure at one seventh.

:::try guess
In which case does the rope give way more? The first time you push where it is slack, the second time where it is pulled twice as strongly. Write down what you expect before you go on.
+++ Ours
Many people expect the first, because the slack part is easier to push. We only want a guess here. The truth will come out soon.
:::

To find out, we need to know what holds a rope. Let its length and its weight be $1$, and let $x$ be the height above the floor. At the height $x$ the rope carries what hangs below, and it feels the pull at the floor as well. So the pull there is $p(x) = \frac17 + x$. Now let the rope stand a little sideways, by $u(x)$ at the height $x$. Then what is above $x$ pulls what is below sideways with the force $p(x)u'(x)$, the pull times the slope. (This is right for small slopes, and we shall look at nothing else.)

:::try balance
A force pushes sideways, with $f(x)$ per length. The rope has come to rest. Look at the piece between $x$ and $x + h$, and find an equation for $u$.
+++ A hint
Three forces act on the piece: one from above, one from below, and the push.
+++ Ours
From above it is pulled with $p(x+h)\,u'(x+h)$ and from below with $-p(x)\,u'(x)$. The push is about $f(x)h$. The sum is $0$. Divide by $h$ and let $h$ tend to $0$: $(pu')' + f = 0$, or
$$-(pu')' = f .$$
:::

And what if one pushes with a finger, at a single place $s$, with the force $1$? Then nothing acts below $s$, and nothing above. So $pu'$ is constant on both sides, and at $s$ it falls by $1$. The rope has a *kink* there.

:::try triangle
Begin with the easiest case, an even string with the pull $p = 1$ everywhere. It is held at $x = 0$ and $x = 1$ and pushed at $s$ with the force $1$. How far does it give way at $x$? What happens if one exchanges $x$ and $s$?
+++ A hint
A triangle with the tip over $s$. How high must it be?
+++ Ours
If the tip has the height $h$, the slopes are $\frac hs$ and $-\frac h{1-s}$. So $\frac hs + \frac h{1-s} = 1$, and $h = s(1-s)$. Therefore the string gives way at $x$ by $x(1-s)$ if $x \le s$, and by $s(1-x)$ if $x \geq s$.

Exchange the two places, and one formula turns into the other. The number is the same.
:::

:::piece rope
:::

*Move the hand that pushes and the eye that looks, and exchange them.* There are three ropes: the even string, the one in the stairwell, and one with a wild pull.

:::answer 0
A first answer, however rough. **What does a rope know of its two ends?** You push at one place. Which part of the rope decides what happens at another one?
:::

# Two shapes for two ends
@ Why may one exchange the places?

The picture says that the exchange always works. It is hard to believe that a wild rope is as fair as a triangle. Let us build the shape.

Below the push the rope has to be $0$ at the floor, and $pu'$ is constant. This leaves one shape up to a factor: $u_1(x) = \int_0^x\frac{dt}{p(t)}$. Above the push it has to be $0$ at the ceiling, and again there is one shape up to a factor: $u_2(x) = \int_x^1\frac{dt}{p(t)}$. *One shape fits the lower end, one fits the upper end, and the push glues them together.*

:::try glue
Glue them at $s$. How far does the rope give way at $x$, if $x \leq s$, and if $x \ge s$?
+++ A hint
At $s$ the two parts must meet. Take $k\,u_2(s)\,u_1(x)$ below $s$ and $k\,u_1(s)\,u_2(x)$ above.
+++ Another hint
Now use that $pu'$ falls by $1$ at $s$.
+++ Ours
Both parts have the value $k\,u_1(s)u_2(s)$ at $s$, so they meet. We have $pu_1' = 1$ and $pu_2' = -1$. So $pu'$ is $k\,u_2(s)$ below and $-k\,u_1(s)$ above, and it falls by $k(u_1(s) + u_2(s))$. The sum $u_1 + u_2$ is the same number everywhere, the integral $R$ of $\frac1p$ over the whole rope. So $k = \frac1R$, and the rope gives way by
$$G(x, s) = \frac{u_1(x)\,u_2(s)}R \quad (x \le s), \qquad G(x, s) = \frac{u_1(s)\,u_2(x)}R \quad (x \ge s) .$$
:::

Here the fairness can be seen: $G(x, s) = G(s, x)$. In both cases one takes $u_1$ at the lower place and $u_2$ at the upper one.

For the rope in the stairwell $u_1(x) = \ln(1 + 7x)$, and $R = \ln8$. At $\frac17$ this gives $u_1 = \ln2$, and at $\frac37$ it gives $u_2 = \ln8 - \ln4 = \ln2$. So both measurements give $\frac{(\ln2)^2}{\ln8} = \frac{\ln2}3 = 0.231$. The two are equal.

There is another way to see the fairness, without any shape. It only uses that a bent rope stores the work that was put into it.

:::try work
Two hands push at two places $A$ and $B$, each with a force that grows slowly from $0$ to $1$. In the first plan the hand at $A$ begins, and when it has reached the force $1$ and keeps it, the other one starts. In the second plan $B$ begins. Compute the work in both plans.
+++ A hint
A force that grows evenly from $0$ to $1$ while its place moves evenly by $d$ does the work $\frac d2$. A force that stays $1$ while its place moves by $d$ does the work $d$.
+++ Ours
Write $G(A, B)$ for the way of $A$ under a push at $B$. In the first plan the first hand does the work $\frac12G(A, A)$. While the second one pushes, it does the work $\frac12G(B, B)$. But meanwhile the place $A$ moves on by $G(A, B)$, and the hand there still pushes with the force $1$. So the whole work is
$$\tfrac12G(A, A) + \tfrac12G(B, B) + G(A, B) .$$
In the second plan the last term is $G(B, A)$. In the end both hands push with the force $1$ in both plans, and the rope has the same shape and has stored the same work. So $G(A, B) = G(B, A)$.
:::

This argument would do for a bridge or a table as well. It needs that the ways of several pushes add up, and that no work gets lost.

If a load $f$ is spread along the rope, it is a sum of many small pushes, $f(s)\,ds$ at each $s$. So the shape is
$$u(x) = \int_0^1G(x, s)\,f(s)\,ds .$$
Whoever knows $G$ has solved the equation for all loads at once. Such functions are named after George Green, a miller near Nottingham who had taught himself most of his mathematics, and who used them in an essay on electricity in $1828$.

:::try softest
A rope is softest where a push moves the pushed place most. Where is this for the rope in the stairwell? The pull is weakest at the floor. Why is the rope not softest there?
+++ A hint
$G(s, s) = \frac{u_1(R - u_1)}R$, with $u_1 = u_1(s)$. For which value of $u_1$ is this greatest?
+++ Ours
It is greatest for $u_1 = \frac R2$. So $\ln(1 + 7s) = \frac12\ln8$, that is, $1 + 7s = \sqrt8$, and $s = 0.26$. Near the floor the pull is weak, but the floor is near and holds the rope. The softest place lies between, where the way to both ends is equally hard: each side has half of $\int\frac{dt}p$.
:::

:::try recover
Somebody pushes at every place $s$ with the force $1$ and writes down how far *this very place* gives way, the number $g(s) = G(s, s)$. The rope itself is hidden in a wall. Can one find the pull $p(x)$ from $g$?
+++ A hint
$g(s) = \frac{u_1(R - u_1)}R$. What is the greatest value of $g$?
+++ Another hint
The function $u_1$ grows from $0$ to $R$. At which places do you need the smaller solution of the quadratic equation, and at which the larger one?
+++ Ours
The product $u_1(R - u_1)$ is greatest for $u_1 = \frac R2$, and somewhere on the rope this is reached, since $u_1$ grows continuously from $0$ to $R$. So the greatest value of $g$ is $\frac R4$, and one knows $R$. At each place $u_1$ is one of the two solutions of $u_1^2 - Ru_1 + Rg = 0$: the smaller one up to the place where $g$ is greatest, and the larger one after it. So one knows $u_1$, and $p = \frac1{u_1'}$.

The rope cannot hide its pull from somebody who may push it everywhere.
:::

## A constant that does not care

Was the fairness only a matter of the simple formula? Let the rope be tied to the wall with many weak springs. If it stands out by $u$, they push it back with the force $qu$ per length, where $q(x) \geq 0$ may change along the rope. Then
$$-(pu')' + qu = f ,$$
and there are no simple formulas any more. But there are still a shape $u_1$ that fits the lower end and a shape $u_2$ that fits the upper one.

:::law Two shapes exchange a constant
Let $u$ and $v$ be solutions of the same equation $-(pu')' + qu = 0$. Then $p\,(u'v - uv')$ is the same number at all places.
:::

:::try exchange
Prove it, and show with it that $G(x, s) = G(s, x)$ holds for a rope with springs too.
+++ A hint
Take the derivative of $(pu')v - u(pv')$.
+++ Ours
The derivative is $(pu')'v + pu'v' - u'pv' - u(pv')' = quv - uqv = 0$.

Let $u_1$ fit the lower end and $u_2$ the upper one. Glue as before, $k\,u_2(s)u_1(x)$ below $s$ and $k\,u_1(s)u_2(x)$ above. At $s$ the quantity $pu'$ has to fall by $1$, so $k\,p\,(u_1'u_2 - u_1u_2') = 1$, at the place $s$. By the law the bracket with $p$ does not depend on $s$. *So $k$ does not depend on $s$ either*, and this is all we need for the exchange.

(The constant is not $0$. Otherwise $u_1$ would fit the upper end too. Then $\int(pu_1'^2 + qu_1^2)\,dx = 0$, as one sees by integrating $-(pu_1')'u_1 + qu_1^2 = 0$ by parts, and $u_1$ would be $0$.)
:::

Nowhere did we use that $q$ is positive, except to know that the constant is not $0$. This last remark looks like a detail for careful people. It is where the story begins.

# Pushing in time
@ Can a rope move against the push?

So far we have waited until the rope was at rest. Now push it to and fro, with the force $\cos\omega t$ at the place $s$, and look for a motion $u(x)\cos\omega t$ in the same rhythm. Let $w(x) > 0$ be the mass per length. The acceleration of each piece is $-\omega^2u\cos\omega t$, and mass times acceleration is the force. So between the ends, except at $s$,
$$-(pu')' - \lambda wu = 0, \qquad \lambda = \omega^2 .$$

This is the equation with the springs, with a *negative* $q$. The motion acts like springs that push the wrong way.

:::try shake
Take the even string, $p = w = 1$. Which shape does it have if one pushes at $s$ in the rhythm $\omega$? How far does the middle move if one pushes at the middle?
+++ A hint
The shape that fits the lower end is $\sin\omega x$. Which one fits the upper end?
+++ Ours
$u_1 = \sin\omega x$ and $u_2 = \sin\omega(1-x)$. The constant is $u_1'u_2 - u_1u_2'$, and at $x = 0$ it is $\omega\sin\omega$. So, if $\sin\omega \ne 0$, for $x \le s$
$$u(x) = \frac{\sin\omega x\,\sin\omega(1-s)}{\omega\sin\omega} .$$
For $x = s = \frac12$ this is $\frac{\sin^2(\omega/2)}{\omega\sin\omega} = \frac{\tan(\omega/2)}{2\omega}$. For very slow rhythms it is nearly $\frac14$, as for a rope at rest. For $\omega = \frac{3\pi}2$ it is $-\frac1{3\pi}$.
:::

A *negative* number! When the hand pushes to the right, the place under the hand is on the left. Nobody can feel this with a rope at rest.

:::piece drive
:::

*Make the rhythm faster, slowly.* The picture shows the string at the moment when the hand pushes upwards most strongly.

At $\omega = \pi$ something breaks. The rope swings more and more widely when one comes near this rhythm, and at the rhythm itself there is no shape at all, for most places $s$. Here $\sin\pi x$ fits *both* ends. The rope can swing in this way without being pushed. A number $\lambda$ for which there is a shape $v \neq 0$ that needs no push and fits both ends is called a *tone* of the rope.

But if one pushes the string exactly in its middle, with the rhythm $2\pi$, nothing bad happens, though $4\pi^2$ is a tone.

:::law When the rhythm is a tone
Let $f$ be a load, and look for a shape with $-(pu')' - \lambda wu = f$ that is $0$ at both ends.
- If $\lambda$ is no tone, there is exactly one.
- If $\lambda$ is a tone with the shape $v$, there is one exactly if $\int_0^1fv\,dx = 0$. (For a push at the single place $s$ this means $v(s) = 0$.)
:::

:::try alternative
Prove it.
+++ A hint
Start at the lower end with $u(0) = 0$ and any slope, and follow the equation. Do you arrive at $0$?
+++ Another hint
For the second part compute the derivative of $p\,(u v' - u'v)$.
+++ Ours
Let $y$ be the solution with $y(0) = 0$, $y'(0) = 0$ and the load $f$, and let $v$ be the one with $v(0) = 0$, $v'(0) = 1$ without load. All solutions with the load that are $0$ at the lower end are $y + cv$. At the upper end we need $y(1) + cv(1) = 0$.

If $\lambda$ is no tone, $v(1) \ne 0$, and there is exactly one $c$. If it is a tone, $v(1) = 0$, and every $c$ will do or none, as $y(1)$ is $0$ or not. (Every shape that belongs to the tone is a multiple of this $v$, since it is fixed by its slope at $0$.) Now
$$\left(p\,(yv' - y'v)\right)' = y(pv')' - (py')'v = -\lambda wyv + (f + \lambda wy)v = fv .$$
At $0$ the bracket is $0$, and at $1$ it is $p(1)y(1)v'(1)$. So $\int_0^1fv\,dx = p(1)\,y(1)\,v'(1)$. As $v'(1) \ne 0$ (otherwise $v$ would be $0$ everywhere), $y(1) = 0$ exactly if the integral is $0$.
:::

For an evenly spread load, $f = 1$, on the even string this is easy to work out. A tone with the shape $\sin n\pi x$ is dangerous only if $\int_0^1\sin n\pi x\,dx \neq 0$, and this happens exactly for odd $n$. A steady wind that swells and falls in the rhythm $2\pi$ leaves the string in peace, though $4\pi^2$ is a tone. It pushes one belly as much as the other, and these two want to go in opposite directions.

In words: a rope can be pushed in the rhythm of one of its tones without harm, if the push has *no share in the shape of this tone*. A bell-ringer who pulls at a still point can pull as long as he or she likes.

:::answer 1
**What does a rope know of its two ends?** At rest one shape came from each end, and a push glued them. What happens if the two are the same shape?
:::

# Counting the bellies
@ Which tones does a rope have?

An even string has the tones $\lambda = \pi^2, 4\pi^2, 9\pi^2, \dots$ The rhythms $\omega$ are as $1$ to $2$ to $3$, and the shapes $\sin n\pi x$ have one belly, two bellies, three. The rope in the stairwell has other rhythms. They are as $1$ to $2.019$ to $3.034$ to $4.048$. The simple numbers are gone. But the bellies are still one, two, three, four.

How does one find the tones of a rope? One shoots. Choose a number $\lambda$, start at the lower end with $u = 0$ and some slope, follow the equation, and see where one arrives.

:::piece shoot
:::

*Look for the $\lambda$ for which the shape arrives at $0$.* On the right side the same shot is drawn in another way, as the path of the point with the coordinates $pu'$ and $u$.

Watch the arrival when $\lambda$ grows. The value at the upper end goes down, then up, then down again. It is hard to make a proof out of this. But the point on the right has an *angle*, and the angle does something simpler.

Write $pu' = r\cos\theta$ and $u = r\sin\theta$, with $r > 0$. This is possible, since $u$ and $u'$ are never both $0$ at the same place, unless $u$ is $0$ everywhere. The rope starts with $\theta = 0$. It is $0$ again exactly where $\theta$ is a multiple of $\pi$.

:::try angle
Show that $\theta' = \frac{\cos^2\theta}p + \lambda w\sin^2\theta$. At which speed does the angle pass a multiple of $\pi$? How many zeros has $u$ before the place where $\theta = n\pi$?
+++ A hint
For a moving point $(X, Y)$ the angle has the speed $\frac{XY' - YX'}{X^2 + Y^2}$.
+++ Ours
With $X = pu'$ and $Y = u$ we have $Y' = \frac{r\cos\theta}p$ and $X' = -\lambda w\,r\sin\theta$. Put this in, and $r^2$ cancels.

Where $\theta$ is a multiple of $\pi$, the speed is $\frac1p > 0$. So the angle passes each multiple of $\pi$ *upwards*, and can never come back over it. Between the start and the place where $\theta = n\pi$ it has passed $\pi, 2\pi, \dots, (n-1)\pi$, each once. So $u$ has $n - 1$ zeros in between, and $n$ bellies.
:::

So $\lambda$ is a tone exactly if the angle at the upper end is a multiple of $\pi$. Now we only have to see how this last angle depends on $\lambda$.

:::try grows
Show that the angle at the upper end grows strictly if $\lambda > 0$ grows.
+++ A hint
A dot shall mean the derivative with respect to $\lambda$. For the point with the coordinates $X = pu'$ and $Y = u$ we have $r^2\dot\theta = X\dot Y - Y\dot X$. What is the derivative of this along the rope?
+++ Another hint
Use $X' = -\lambda wY$ and $Y' = \frac Xp$, and the same with dots.
+++ Ours
Let the shots all start with $X = 1$ and $Y = 0$, so that $\dot X = \dot Y = 0$ at the start. From $X' = -\lambda wY$ we get $\dot X' = -wY - \lambda w\dot Y$, and from $Y' = \frac Xp$ we get $\dot Y' = \frac{\dot X}p$. So
$$(X\dot Y - Y\dot X)' = -\lambda wY\dot Y + \tfrac1pX\dot X - \tfrac1pX\dot X + wY^2 + \lambda wY\dot Y = wY^2 .$$
Everything cancels except one square. So at the upper end $r^2\dot\theta = \int_0^1wu^2\,dx > 0$.
:::

:::law One tone for each number of bellies
Let the pull $p$ and the mass $w$ be positive and continuous on the whole rope, the ends included, and let $p$ have a continuous derivative. For each $n = 1, 2, 3, \dots$ there is exactly one tone $\lambda_n$ whose shape has $n$ bellies. We have $0 < \lambda_1 < \lambda_2 < \dots$, the tones grow beyond all bounds, and there are no others.
:::

:::try tones
Complete the proof. You still need where the last angle begins and where it goes.
+++ A hint
For $\lambda = 0$ the quantity $pu'$ is constant.
+++ Another hint
For large $\lambda$: how long does the angle need at most for a half turn? Compare with the case that $p$ is as large as possible and $w$ as small as possible.
+++ Ours
All tones are positive: if $v$ is a shape of the tone $\lambda$, then $\lambda\int wv^2 = -\int(pv')'v = \int pv'^2 > 0$.

For $\lambda = 0$ the point stays on a line parallel to the second axis, so the last angle is below $\frac\pi2$. For $\lambda > 0$ let $P$ be the largest value of $p$ and $m$ the smallest of $w$. Then $\theta' \ge \frac{\cos^2\theta}P + \lambda m\sin^2\theta$, so for a half turn one needs at most the length
$$\int_0^\pi\frac{d\theta}{\frac{\cos^2\theta}P + \lambda m\sin^2\theta} = \pi\sqrt{\frac P{\lambda m}} .$$
For large $\lambda$ this is as small as one likes, and so the last angle is as large as one likes.

It depends continuously on $\lambda$ and grows strictly. So it takes each of the values $\pi, 2\pi, 3\pi, \dots$ exactly once, in this order, and these are the tones.
:::

## Nearly one to two to three

The rhythms $1 : 2.019 : 3.034 : 4.048$ are not those of the even string, but suspiciously close. There is a reason, and it can be found with the angle as well. One only has to measure it with a better scale. Let $\omega = \sqrt\lambda$ and $c = \omega\sqrt{pw}$, and take the angle $\varphi$ with
$$\tan\varphi = \frac{c\,u}{pu'}$$
in the place of $\tan\theta = \frac u{pu'}$. For an even string the point then runs on a circle, evenly.

:::try travel
Let $w$ have a continuous derivative too. Show that
$$\varphi' = \omega\sqrt{\frac wp} + \frac{(pw)'}{4pw}\sin2\varphi .$$
What follows for the $n$-th rhythm $\omega_n = \sqrt{\lambda_n}$?
+++ A hint
The derivative of $\frac u{pu'}$ is $\frac1p + \lambda w\left(\frac u{pu'}\right)^2$. Multiply by $c$, which changes along the rope too.
+++ Another hint
The two angles are multiples of $\pi$ at the same places. And the sine is at most $1$.
+++ Ours
With $z = \frac u{pu'}$ we have $(cz)' = \frac cp + c\lambda wz^2 + \frac{c'}c\,cz$. As $cz = \tan\varphi$, multiply by $\cos^2\varphi$. Because $\frac cp = \frac{\lambda w}c = \omega\sqrt{\frac wp}$, the first two terms give $\omega\sqrt{\frac wp}\,(\cos^2\varphi + \sin^2\varphi)$, and the last gives $\frac{c'}c\sin\varphi\cos\varphi$ with $\frac{c'}c = \frac{(pw)'}{2pw}$. (Where $u' = 0$, the formula holds by continuity.)

At the $n$-th tone $\varphi$ goes from $0$ to $n\pi$, for it gains $\pi$ from each still point to the next. (In between it may turn back for a while.) Let $T = \int_0^1\sqrt{\frac wp}\,dx$. Then $\omega_nT$ differs from $n\pi$ by at most $D = \int_0^1\frac{|(pw)'|}{4pw}\,dx$, *for all $n$ with the same $D$*. So $\frac{\omega_n}n$ tends to $\frac\pi T$.
:::

A wave runs along the rope with the speed $\sqrt{\frac pw}$, so $T$ is the time that it needs from one end to the other. *High tones feel hardly anything of the rope but this time.* For the rope in the stairwell $T = \int_0^1\frac{dx}{\sqrt{1/7 + x}} = 1.382$, and $\frac\pi T = 2.273$. The fourth rhythm divided by $4$ is already $2.271$.

*A whole number has survived.* Pull and thickness can change along the rope in any way. The tones move, the bellies become longer and shorter, and their number is always $1, 2, 3, \dots$ without a gap. Charles Sturm and Joseph Liouville found such things in the $1830$s, and it was new to ask what a solution *looks like* when there is no formula for it.

# The end that is not held
@ What decides if nobody holds the end?

Now take a chain in your hand and let it hang freely. Move your hand a little to and fro. In one rhythm the whole chain swings like a pendulum. In a rhythm more than twice as fast there is a still point in its lower part, and the end whips about.

The chain has the length $1$, and $x$ is the height above its *lower end*. The pull is the weight of what hangs below, so $p(x) = x$. The unit of time can be chosen so that a small swing $u(x)\cos\omega t$ satisfies
$$-(xu')' = \lambda u, \qquad u(1) = 0, \qquad \lambda = \omega^2 .$$

At the lower end the pull is $0$, and all that we have proved was for positive pulls. A rope had two conditions, one for each end. Here only one is left. *Where does the second one come from?*

:::try nail
Perhaps one can nail the lower end down? Let the rope have a small pull $\varepsilon > 0$ at the bottom, so $p = \varepsilon + x$. Hold the upper end at $0$ and move the nail at the bottom sideways by $1$. How far does the place $x = \frac1{100}$ follow, for $\varepsilon = 10^{-6}$? What happens for $\varepsilon \to 0$?
+++ A hint
At rest $(\varepsilon + x)u'$ is constant.
+++ Ours
The shape is $u(x) = 1 - \frac{\ln(1 + x/\varepsilon)}{\ln(1 + 1/\varepsilon)}$. For $\varepsilon = 10^{-6}$ and $x = 10^{-2}$ this is $1 - \frac{9.21}{13.82} = \frac13$. A hundredth of the length above the nail only a third of the move is left. For $\varepsilon \to 0$ it tends to $0$ at each fixed $x > 0$, since both logarithms grow like $\ln\frac1\varepsilon$.

So in the limit the nail loses its hold. What one does to the last point, the rope does not feel.
:::

So let us ask the equation itself what it allows at the bottom.

:::try series
Look for a solution of $(xu')' + \lambda u = 0$ as a power series $a_0 + a_1x + a_2x^2 + \dots$ How many numbers may one choose?
+++ Ours
The coefficient of $x^n$ in $(xu')'$ is $(n+1)^2a_{n+1}$. So $a_{n+1} = -\frac{\lambda a_n}{(n+1)^2}$. Only $a_0$ is free. With $a_0 = 1$ one gets $u = B(\lambda x)$, where
$$B(z) = 1 - z + \frac{z^2}{(2!)^2} - \frac{z^3}{(3!)^2} + \dots$$
The series converges for all $z$.
:::

But an equation of second order has two solutions that are not multiples of each other. One is missing.

:::try logarithm
Let $u$ be a solution for $x > 0$ that is not a multiple of $y = B(\lambda x)$. Show that $u$ is not bounded near $x = 0$. How does it behave?
+++ A hint
Two shapes exchange a constant: $x\,(u'y - uy') = k$.
+++ Another hint
What is the derivative of $\frac uy$?
+++ Ours
Here $k \neq 0$, for otherwise $\left(\frac uy\right)' = 0$ near $0$, where $y \neq 0$, and $u$ would be a multiple of $y$. Near $0$ the function $y$ is close to $1$, and
$$\left(\frac uy\right)' = \frac{u'y - uy'}{y^2} = \frac k{x\,y^2} .$$
So $\frac uy$ behaves like $k\ln x$, and it grows beyond all bounds when $x$ tends to $0$.
:::

This decides it. The end of a chain does not fly away to infinity. *That the shape stays bounded is the second condition.* Nobody has to impose it. It leaves one shape up to a factor, just like an end that is held.

:::piece chain
:::

*Choose the rhythm.* The shape always behaves well at the lower end. Whether it fits the hand at the top is another question. The threads beside it carry small weights that swing in the same rhythm as the chain in its tones.

:::try drumhead
A round drum with the radius $1$ is held at its rim. If it swings in the same way in all directions, the shape $f(r)$ depends only on the distance $r$ from the centre, and it satisfies $f'' + \frac1rf' + \mu f = 0$. What has it to do with the chain?
+++ A hint
Let $x = r^2$ and $f(r) = u(r^2)$.
+++ Ours
$f' = 2ru'$ and $f'' = 2u' + 4r^2u''$. So $f'' + \frac1rf' = 4\,(xu'' + u') = 4\,(xu')'$, and the equation becomes $-(xu')' = \frac\mu4u$. It is the hanging chain! The free end of the chain is the *centre* of the drum, and the hand is the rim. The tones are $\mu = 4\lambda$. Nobody holds the centre of a drum, and nobody has to say anything about it. That the shape is bounded there is enough.
:::

So the tones of the chain are the numbers $\lambda$ with $B(\lambda) = 0$. They are $1.4458$, $7.6178$, $18.7218$, $34.7600$, and so on. Daniel Bernoulli found this series for the hanging chain in the $1730$s.

:::try threads
A small weight on a thread of the length $L$ swings with $\omega^2 = \frac gL$, where $g$ is the gravity. For a chain of the length $\ell$ our $\lambda$ is $\frac{\ell\omega^2}g$. How long must the thread be, in parts of the chain, so that the weight swings as fast as the chain in its first tone? In its second one? Add up the first four.
+++ Ours
$\frac L\ell = \frac1\lambda$. So the threads are $0.692$, $0.131$, $0.053$ and $0.029$ chains long. Together that is $0.905$.

The next ones are $0.018$, $0.012$, $0.009$, … It looks as if all threads together were exactly as long as the chain. Why on earth should they?
:::

:::try stillpoint
In its second tone the chain has one still point. At which height is it? What does the part below it do?
+++ A hint
The shape is $B(\lambda_2x)$. Where is it $0$?
+++ Ours
It is $0$ where $\lambda_2x = \lambda_1$, so at $x = \frac{1.4458}{7.6178} = 0.19$. The part below is a chain of this length that hangs from the still point and swings in its own first tone. In general the lower part of a chain knows nothing of what is above it, except the rhythm.
:::

:::answer 2
**What does a rope know of its two ends?** You have now seen an end that is held and an end that is free. What do they have in common? And what can one say about the tones of a rope without calculating a single one of them?
:::

# Every shape
@ Are the tones all that a rope can do?

A rope can swing in its tones, and in mixtures of them. Is this all? If one pulls the rope into some shape and lets it go, will the motion be a mixture of tones? Perhaps something is missing from the list. We shall see that the still points know the answer.

From now on the rope has $p$ and $w$ as in the law on the tones, and $u_n$ is the shape of the tone $\lambda_n$. A *shape* shall be any continuous function that is $0$ at both ends and consists of finitely many smooth pieces. For two shapes let
$$\langle f, g\rangle = \int_0^1w\,f\,g\,dx, \qquad E(f, g) = \int_0^1p\,f'g'\,dx .$$
We write $M(f) = \langle f, f\rangle$ and $E(f) = E(f, f)$. The one measures how large a shape is, the other how much it is stretched.

:::try perpendicular
Show that $E(u_n, f) = \lambda_n\langle u_n, f\rangle$ for every shape $f$. What follows for two different tones?
+++ Ours
Integrate by parts, piece by piece. As $f$ is continuous and $0$ at the ends, $\int pu_n'f' = -\int(pu_n')'f = \lambda_n\int wu_nf$.

For $f = u_m$ we can do it in both ways: $\lambda_n\langle u_n, u_m\rangle = E(u_n, u_m) = \lambda_m\langle u_n, u_m\rangle$. So if $n \ne m$, both $\langle u_n, u_m\rangle$ and $E(u_n, u_m)$ are $0$. *The shapes of different tones are perpendicular, in both measures.*
:::

Make each $u_n$ so large that $M(u_n) = 1$. Then the share of $u_n$ in a shape $f$ is $c_n = \langle f, u_n\rangle$, and after the first $n$ shares have been taken away there remains
$$r_n = f - c_1u_1 - \dots - c_nu_n .$$
It is perpendicular to $u_1, \dots, u_n$ in both measures. We want to show that $M(r_n)$ tends to $0$.

:::piece mix
:::

*Build a kinked rope out of tones.* Move the kink and add more and more tones.

The key is a calculation that looks like a trick. It compares a shape with one of the tones, belly by belly.

:::law Between the still points
Let $g$ be a shape that is $0$ at all zeros of $u_n$. Then $E(g) \ge \lambda_nM(g)$.
:::

:::try jacobi
Prove it. On a single belly, where $u_n$ is not $0$, write $v = u_n$ and compute the derivative of $\frac{pv'g^2}v$.
+++ A hint
$(pv')' = -\lambda_nwv$. The rest can be brought into the form of a square.
+++ Ours
The derivative is
$$\frac{(pv')'g^2}v + \frac{2pv'gg'}v - \frac{pv'^2g^2}{v^2} = -\lambda_nwg^2 + pg'^2 - p\left(g' - \frac{v'g}v\right)^2 .$$
Integrate over the belly. At its two ends $v$ is $0$ with a slope that is not $0$, and $g$ is $0$ as well. So $\frac{g^2}v$ tends to $0$ there, and the left side gives $0$. Thus over each belly $\int pg'^2 - \lambda_n\int wg^2 = \int p\left(g' - \frac{v'g}v\right)^2 \ge 0$. Add up all bellies.
:::

But $r_n$ is not $0$ at the still points of any tone. Here comes the idea. The shape $u_{n+1}$ has just $n$ still points between the ends, and there are $n$ tones below it. *One can use the lower tones to push the shape to $0$ at all these points.*

:::try fit
Let $z_1, \dots, z_n$ be the zeros of $u_{n+1}$ between the ends. Show that there is a mixture $h = b_1u_1 + \dots + b_nu_n$ for which $r_n + h$ is $0$ at all $z_j$.
+++ A hint
These are $n$ linear equations for $n$ numbers. When have such equations a solution for every right side?
+++ Another hint
Suppose that a mixture $h$ is $0$ at all $z_j$. Compare $E(h)$ and $M(h)$ in two ways.
+++ Ours
It is enough to show that only the mixture with all $b_k = 0$ is $0$ at all $z_j$. Let $h$ be such a mixture. By the last law $E(h) \ge \lambda_{n+1}M(h)$. On the other hand the $u_k$ are perpendicular in both measures, so
$$E(h) = \lambda_1b_1^2 + \dots + \lambda_nb_n^2 \le \lambda_n(b_1^2 + \dots + b_n^2) = \lambda_nM(h) .$$
As $\lambda_n < \lambda_{n+1}$, this gives $M(h) = 0$.
:::

:::law Every shape is a mixture
For each shape $f$ and each $n$ we have $E(r_n) \ge \lambda_{n+1}M(r_n)$, and so
$$M(r_n) \le \frac{E(f)}{\lambda_{n+1}} .$$
This tends to $0$.
:::

:::try complete
Prove it.
+++ A hint
Take $g = r_n + h$ from the last task. The two parts are perpendicular in both measures.
+++ Ours
By Pythagoras $E(g) = E(r_n) + E(h)$ and $M(g) = M(r_n) + M(h)$. The shape $g$ is $0$ at all zeros of $u_{n+1}$, so $E(g) \ge \lambda_{n+1}M(g)$. And $E(h) \le \lambda_nM(h)$, as we saw. Together
$$E(r_n) \ge \lambda_{n+1}M(r_n) + \lambda_{n+1}M(h) - E(h) \ge \lambda_{n+1}M(r_n) .$$
Finally $f = r_n + (c_1u_1 + \dots + c_nu_n)$ is again a sum of two perpendicular parts, so $E(r_n) \le E(f)$.
:::

So nothing is missing. If one pulls the rope into a shape $f$, holds it at rest and lets it go, it will move as $c_1u_1\cos\omega_1t + c_2u_2\cos\omega_2t + \dots$, each tone in its own rhythm and with its own share. For the even string this says that every shape is a sum of sine curves, and for each other rope it is the same with curves that have no name. *And the reason was that the number of still points has no gap.* If one tone had been left out, there would have been one still point too many.

:::try lowest
What does the law say for $n = 0$? Use it to find an upper bound for the lowest tone of the rope in the stairwell, with the shape $f = x(1-x)$.
+++ A hint
For $n = 0$ nothing is taken away, and $r_0 = f$.
+++ Ours
$E(f) \ge \lambda_1M(f)$ for each shape. So *every* shape, however badly it is chosen, gives an upper bound $\frac{E(f)}{M(f)}$ for the lowest tone. With $p = \frac17 + x$ and $w = 1$:
$$E(f) = \int_0^1\left(\tfrac17 + x\right)(1 - 2x)^2dx = \left(\tfrac17 + \tfrac12\right)\tfrac13 = \tfrac3{14}, \qquad M(f) = \tfrac1{30} .$$
So $\lambda_1 \le \frac{90}{14} = 6.43$. The truth is $5.035$.
:::

# What the pushes know
@ Can one find the tones without hearing one?

Push the rope at $s$ with the force $1$, and let it come to rest. The kinked shape $G(x, s)$ is a shape in our sense. So it is a mixture of tones. What are its shares?

:::try shares
Let $f(x) = G(x, s)$ for a fixed $s$ between the ends. Show that $E(f, g) = g(s)$ for each shape $g$. What is the share of $u_n$ in $f$?
+++ A hint
$pf'$ is constant on both sides of $s$ and falls by $1$ at $s$.
+++ Ours
Let $pf' = c$ below $s$ and $c - 1$ above. Then $E(f, g) = c\int_0^sg' + (c-1)\int_s^1g' = c\,g(s) - (c-1)\,g(s) = g(s)$, as $g$ is $0$ at the ends.

So $u_n(s) = E(f, u_n) = \lambda_n\langle f, u_n\rangle$, and the share is $c_n = \frac{u_n(s)}{\lambda_n}$.
:::

*A push speaks to every tone, and to each one by how much that tone moves at the place of the push.* With $g = f$ we also get $E(f) = f(s) = G(s, s)$. This is how far the pushed place itself gives way.

:::law A push contains all tones
For each place $s$
$$G(s, s) = \frac{u_1(s)^2}{\lambda_1} + \frac{u_2(s)^2}{\lambda_2} + \frac{u_3(s)^2}{\lambda_3} + \dots$$
If one takes the mean over all places, with the mass as the weight, one gets
$$\int_0^1w(s)\,G(s, s)\,ds = \frac1{\lambda_1} + \frac1{\lambda_2} + \frac1{\lambda_3} + \dots$$
:::

:::try trace
Prove it. Start with $E(r_n)$ for the shape $f(x) = G(x, s)$.
+++ A hint
By Pythagoras $E(r_n) = E(f) - \lambda_1c_1^2 - \dots - \lambda_nc_n^2$. This is just the difference between the two sides of the first formula, after $n$ terms.
+++ Another hint
Show also that $E(r_n) = r_n(s)$. So if $E(r_n)$ is not small, $r_n$ is not small at $s$, and as it cannot be steep on average, it is not small near $s$ either. But $M(r_n)$ is small.
+++ Ours
As $r_n$ is perpendicular to the tones that were taken away, $E(r_n) = E(f, r_n) = r_n(s)$. Call this number $e$. It is the difference of the two sides after $n$ terms, so it is at least $0$ and falls with $n$, and $e \le G(s, s) \leq C$ for some $C$ that is good for all $s$.

How fast can $r_n$ change? By the inequality of Cauchy and Schwarz $|r_n(x) - r_n(s)|^2 \le \left|\int_s^x\frac{dt}p\right|E(r_n) \le K|x - s|\,e$, where $K$ is the greatest value of $\frac1p$. So for $|x - s| \le \frac e{4K}$ we have $r_n(x) \ge \frac e2$. (As $r_n$ is $0$ at the ends, these $x$ lie on the rope.) With the smallest value $m$ of $w$ it follows that
$$M(r_n) \ge m\cdot\frac{e^2}4\cdot\frac e{2K} .$$
But $M(r_n) \le \frac{E(f)}{\lambda_{n+1}} \le \frac C{\lambda_{n+1}}$. So $e^3 \le \frac{8KC}{m\,\lambda_{n+1}}$, and $e$ tends to $0$, at the same pace for all $s$.

So the first formula holds, and as the pace is the same for all $s$, one may integrate term by term. The integrals of $wu_k^2$ are $1$.
:::

On the left there are only pushes, and the rope is at rest. On the right there are only tones, all of them, also those that nobody will ever hear.

:::try even
What does this say for the even string?
+++ Ours
There $G(s, s) = s(1-s)$, with the integral $\frac16$, and $\lambda_n = n^2\pi^2$. So $\frac1{\pi^2} + \frac1{4\pi^2} + \frac1{9\pi^2} + \dots = \frac16$, and
$$1 + \frac14 + \frac19 + \frac1{16} + \dots = \frac{\pi^2}6 .$$
Euler's famous sum is the *mean yielding of a string*.
:::

:::piece sums
:::

*The dark bar is what the pushes say, the pieces of the other one are the tones.* Choose a rope and add the tones one by one.

For the rope in the stairwell the pushes give $\int_0^1\frac{\ln(1 + 7s)\left(\ln8 - \ln(1 + 7s)\right)}{\ln8}\,ds = \frac97 - \frac2{\ln8} = 0.3239$. There is no simple formula for its tones, and still we know the sum of all their reciprocals exactly.

:::try chainsum
And the threads? For the hanging chain a push at $s$ with the force $1$ gives a shape that is constant below $s$ and $0$ at the hand. What is $G(s, s)$, and what is its mean? (The proof has to be changed a little, since the pull is $0$ at the end. At each place $s > 0$ it works as before.)
+++ A hint
Below $s$ the quantity $xu'$ is $0$, for a bounded shape. Above $s$ it is $-1$.
+++ Ours
Above $s$ we have $u' = -\frac1x$ and so $u = -\ln x$, and below $s$ the shape is $-\ln s$. So $G(s, s) = -\ln s$, and
$$\int_0^1(-\ln s)\,ds = 1 .$$
So *all threads together are exactly as long as the chain*.

What has to be changed: the angle is followed from a small place on, the calculation for the bellies works also for the lowest belly, since $xv'\frac{g^2}v$ tends to $0$ at the free end, and the pace of $e$ is now the same only for all $s$ above a fixed place. As all terms are positive and the partial sums stay below $-\ln s$, one may still integrate term by term.
:::

:::try firsttone
Let $T_1 = \sum\frac1{\lambda_n}$ and $T_2 = \sum\frac1{\lambda_n^2}$. Show that $\frac1{\sqrt{T_2}} < \lambda_1 < \frac{T_1}{T_2}$. How can one get $T_2$ from pushes?
+++ A hint
For the second question compute $M(f)$ for $f(x) = G(x, s)$ in two ways.
+++ Ours
$\frac1{\lambda_1^2} < T_2$ is clear. And $T_2 = \sum\frac1{\lambda_n}\cdot\frac1{\lambda_n} < \frac1{\lambda_1}T_1$, as $\lambda_n > \lambda_1$ for $n > 1$.

By the law on mixtures $M(f) = \sum c_n^2 = \sum\frac{u_n(s)^2}{\lambda_n^2}$. Integrate over $s$ with the weight $w$:
$$T_2 = \int_0^1\!\!\int_0^1w(x)\,w(s)\,G(x, s)^2\,dx\,ds .$$
For the rope in the stairwell this is $0.04257$. So $4.84 < \lambda_1 < 7.61$, from pushes alone. For the even string the double integral is $\frac1{90}$, and one gets $1 + \frac1{16} + \frac1{81} + \dots = \frac{\pi^4}{90}$ for nothing.
:::

The rope can even be made to calculate its lowest tone by itself, without a clock and without swinging.

:::try again
Begin with a load $wf_0$ that pushes everywhere to the same side: $f_0 \geq 0$ is continuous and not $0$ everywhere. Let $f_1$ be the shape of the rope at rest under it. Now use $wf_1$ as the load, let $f_2$ be the shape, and so on. What happens to the shapes? What does $\frac{f_k}{f_{k+1}}$ tend to, at each place between the ends?
+++ A hint
Which shape belongs to the load $wu_n$?
+++ Another hint
What happens to the share $c_n$ in one step? Compare it with the first one.
+++ Ours
The load $wu_n$ gives the shape $\frac{u_n}{\lambda_n}$. In general, if $g$ is the shape under $wf$, then $\langle f, u_n\rangle = E(g, u_n) = \lambda_n\langle g, u_n\rangle$. So in each step the share of $u_n$ is divided by $\lambda_n$.

The first shape has a single belly. So $u_1$ has everywhere the same sign, and the first share $c_1 = \langle f_0, u_1\rangle$ is not $0$. After $k$ steps the shares are $\frac{c_n}{\lambda_n^k}$. The first one wins, since all other $\lambda_n$ are larger. So $\lambda_1^kf_k$ tends to $c_1u_1$ in the sense of $M$. After one step more this holds at each place too, because the shape at $x$ is an integral of $G(x, s)$ with the load, and so it changes little if the load changes little in this sense. Therefore $\frac{f_k}{f_{k+1}}$ tends to $\lambda_1$ at each place between the ends.
:::

*One only pushes, looks, and pushes with what one has seen.* For the rope in the stairwell, beginning with $f_0 = 1$, the quotients in the middle of the rope are $4.48$, $5.02$, $5.04$, $5.04$. The truth is $5.035$.

# A rope without tones
@ How badly may an end behave?

The free end of the chain was gentle. The pull falls to $0$ there, but like $x$. What if it falls faster? Suppose that somebody has made a rope of even mass with the pull $p(x) = x^2$:
$$-(x^2u')' = \lambda u, \qquad u(1) = 0 .$$

:::try oscillate
Look for solutions of the form $x^a$. For which $\lambda$ is there a shape that is bounded near $0$?
+++ A hint
$a(a+1) = -\lambda$. When are the solutions real?
+++ Another hint
For $\lambda > \frac14$ write $a = -\frac12 \pm i\kappa$ and take the real and the imaginary part.
+++ Ours
From $(x^2\,ax^{a-1})' = a(a+1)x^a$ we get $a(a+1) = -\lambda$, so $a = -\frac12 \pm \sqrt{\frac14 - \lambda}$.

For $\lambda > \frac14$ let $\kappa = \sqrt{\lambda - \frac14}$. The shape with $u(1) = 0$ is $x^{-1/2}\sin(\kappa\ln x)$ up to a factor. Towards $0$ it swings to and fro infinitely often, wider and wider. For $\lambda = \frac14$ it is $x^{-1/2}\ln x$. For $\lambda < \frac14$ it is $x^{a_1} - x^{a_2}$ with $a_2 < -\frac12$, and it is not bounded either. So there is no bounded shape for any $\lambda$.
:::

*This rope has no tone at all.* No shape that is held at the top stays bounded at the lower end. One can see the reason in the time that a wave needs. Along this rope it runs with the speed $\sqrt{\frac pw} = x$, and to the end it would need the time $\int_0^1\frac{dx}x$, which is infinite. For the chain it is $\int_0^1\frac{dx}{\sqrt x} = 2$. A tone is a wave that runs to both ends and meets itself again. Here it never comes back from the lower end.

The pushes know this too. For a push at $s$ the shape that is bounded at the bottom is $\frac1s - 1$ up to $s$, so $G(s, s) = \frac1s - 1$, and the mean over all places is infinite.

Where is the border between the gentle chain and this rope? Let the pull be $p(x) = x^a$ with some $a \ge 0$, the mass be even, and the upper end be held.

:::try border
For which $a$ can one hold the lower end with a nail? For which $a$ does a wave come back from it? Push at $s$ and take the mean of $G(s, s)$ over all places, where $x^au'$ is $0$ below the push.
+++ A hint
At rest the shapes are the constants and $\int\frac{dx}{x^a}$.
+++ Ours
A nail works if there is a shape at rest that is $0$ at the bottom and not $0$ everywhere. This needs that $\int_0^1\frac{dx}{x^a}$ is finite, so $a < 1$. The time of the wave is $\int_0^1\frac{dx}{x^{a/2}}$, which is finite for $a < 2$.

Below the push the shape is constant, and above it $x^au' = -1$. So $G(s, s) = \int_s^1\frac{dx}{x^a}$. If one takes the mean over $s$, each $x$ is counted for all $s$ below it, and one gets
$$\int_0^1\frac{x}{x^a}\,dx = \frac1{2 - a} \quad\text{for } a < 2,$$
and something infinite for $a \ge 2$. For $a = 1$ this is the $1$ of the threads.
:::

So there are three kinds of ends. For $a < 1$ the end has to be told what to do, and one can hold it or let it go. For $1 \le a < 2$ it knows by itself: the nail has no hold, and still the wave comes back. For $a \geq 2$ it is so far away, for a wave, that nothing comes back from there.

## Four problems

:::try ring
**The end on a ring.** An even string, $p = w = 1$, is held at $x = 1$. At $x = 0$ it is tied to a ring that slides sideways on a pole without friction, so that the slope there is $0$. Find $G(s, s)$ and the tones. Which sum do you get? (It is the case $a = 0$ of the rope with the pull $x^a$, if its lower end is let go.)
+++ A hint
The shape that fits the ring at rest is constant.
+++ Ours
For a push at $s$ the shape is $1 - s$ up to $s$ and $1 - x$ after it. So $G(s, s) = 1 - s$, with the mean $\frac12$. The shapes of the tones are $\cos\omega x$ with $\cos\omega = 0$, so $\omega = \frac\pi2, \frac{3\pi}2, \dots$ (The proofs for two held ends work here as well: at the ring the slope is $0$ in place of the value, and no boundary term appears.) So $\frac4{\pi^2}\left(1 + \frac19 + \frac1{25} + \dots\right) = \frac12$, and the sum over the odd numbers is $\frac{\pi^2}8$.
:::

:::try silent
**The place that stays at rest.** A rope with $p$ and $w$ as in the law on the tones is pushed at $s$ in a rhythm that is not one of its tones. Somewhere below, at $x < s$, a lamp hangs on the rope and shall not move. For which rhythms does this happen? Which of them do not depend on the place above the lamp where one pushes?
+++ A hint
Below the push the shape is a multiple of the one that fits the lower end.
+++ Ours
Below $s$ the shape is $k\,u_2(s)\,u_1$, where $u_1$ fits the lower end for this rhythm. If $u_2(s) \neq 0$, the lamp rests exactly if $u_1(x) = 0$. This means that $\lambda$ is a tone of the *piece of the rope below the lamp*, held at both ends. The place $s$ does not occur in this condition.

If $u_2(s) = 0$, then everything below $s$ is at rest. In this case $\lambda$ is a tone of the piece above $s$, and this does depend on the place of the push.
:::

:::try thicker
**A thicker rope.** Two ropes have the same pull. The mass per length of the second is at every place at least as large as that of the first, and somewhere it is larger. Show that every tone of the second is lower than the tone of the first with the same number of bellies.
+++ A hint
Let the mass change slowly from the one to the other, $w_\tau = w + \tau d$ with $d \ge 0$. How does the last angle change with $\tau$, for a fixed $\lambda > 0$?
+++ Ours
We do the same calculation as for the growth with $\lambda$. Now a dot is the derivative with respect to $\tau$. The term $\lambda w$ in the equation changes by $\lambda d$, and one gets $r^2\dot\theta = \int_0^1\lambda\,d\,u^2\,dx$ at the upper end. It is positive, since $d \geq 0$ is positive on some interval, and $u$ has only finitely many zeros. So for each $\lambda > 0$ the last angle of the second rope is larger. At $\lambda = \lambda_n$ of the first rope it is already beyond $n\pi$, and so its own $n$-th tone comes earlier.
:::

:::try factorials
**A series that converges nowhere.** Near a bad end one often finds only series that do not converge. Look for a power series for $x^2y' + y = x$. Then show that
$$y(x) = \int_0^\infty\frac{x\,e^{-t}}{1 + xt}\,dt \qquad (x > 0)$$
is a solution, and that the first $n$ terms of the series differ from it by at most $n!\,x^{n+1}$. How exactly do you get $y\left(\frac1{10}\right)$?
+++ A hint
The coefficients satisfy $a_{n+1} = -na_n$ for $n \ge 1$.
+++ Another hint
$\frac1{1 + z} = 1 - z + z^2 - \dots \pm z^{n-1} \mp \frac{z^n}{1 + z}$ for each $n$. And $\int_0^\infty t^ne^{-t}\,dt = n!$.
+++ Ours
The series is $x - x^2 + 2x^3 - 6x^4 + \dots$, with the terms $(-1)^n\,n!\,x^{n+1}$. For each $x \ne 0$ the terms finally grow beyond all bounds, so it converges for no $x \neq 0$.

For the integral: $x^2y' + y = \int_0^\infty e^{-t}\left(\frac{x^2}{(1 + xt)^2} + \frac x{1 + xt}\right)dt$, and the function under the integral is the derivative of $-\frac{x\,e^{-t}}{1 + xt}$ with respect to $t$. So the integral is $x$.

Put $z = xt$ into the finite formula and integrate. The first $n$ terms of the series appear, and the rest is at most $\int_0^\infty x\,(xt)^ne^{-t}\,dt = n!\,x^{n+1}$. For $x = \frac1{10}$ this bound falls until $n = 9$ and $n = 10$, where it is $0.000036$, and then it grows without end. So ten terms give $y$ up to $0.00004$, and a hundred terms give nonsense. *A series can be useless in the long run and excellent in the short one.*
:::

## Still open

**Can one hear a drum?** A rope and its mirror image have the same tones, so one cannot hear on a rope which end is up. For drums, flat regions that are held along the whole rim, Mark Kac asked in $1966$ whether the tones determine the shape. Carolyn Gordon, David Webb and Scott Wolpert found two different drums with the same tones in $1992$. Theirs have corners, and corners that point inwards. *Are there two different drums with the same tones that are convex, or whose rim is smooth?* As far as we know, nobody can say.

**How low can a drum sound?** Let $N(\lambda)$ be the number of the tones of a drum of the area $A$ that are at most $\lambda$. Here $\lambda = \omega^2$ as on the rope, and a tone counts as often as it has independent shapes. For large $\lambda$ it is about $\frac{A\lambda}{4\pi}$, as Hermann Weyl showed. George Pólya conjectured that it is *never more* than that. He proved it for drums with which one can tile the plane. For round drums it was proved only a few years ago. A preprint of October $2026$ by Quanyu Tang and Zuoqin Wang announces a proof for all drums without holes. In December, together with Xiang He, they announced one for all shapes in spaces of very many dimensions. For flat drums with holes in general, and for bodies in our own space, we know of no proof.

:::answer 3
**What does a rope know of its two ends?** Answer for the last time. Say what each end contributes, what happens when the two contributions agree, what always stays a whole number, and what a push at one place knows of all tones.
:::

:::ours
**Our answer.** Each end leaves one shape, up to a factor. An end that is held does this by force, and a free end where the pull dies like $x$ does it by itself, because the other solution flies away. A push at one place glues the two shapes together, and as they exchange a constant, one may exchange the place of the push and the place where one looks.

In some rhythms the two shapes are one and the same. Then the rope needs no push, and it cannot stand a push that has a share in this shape. These are its tones. How high they are depends on every inch of the rope. But their shapes have one belly, two bellies, three, and no number is left out, since an angle that is followed along the rope can only pass upwards. The high ones depend on little more than the time that a wave needs from end to end.

From this alone it follows that every shape is a mixture of tones. So already a push at rest contains all of them. If one pushes at every place and takes the mean of how far it gives way, one gets the sum of the reciprocals of all tones, for a string Euler's sum, and for a hanging chain just its length.

All this needs ends that leave exactly one shape. If the pull dies away too fast, like $x^2$, a wave never comes back, no shape that is held at one end stays bounded at the other, and there is no tone.
:::

:::found
- Why one may exchange the place of a push and the place where one looks
- How to find the pull of a hidden rope
- That a rope can move against the push
- One tone for each number of bellies, on every rope that has pull and mass everywhere
- How a free end chooses its shape by itself
- That the still points prove that every shape is a mixture of tones
- Euler's sum as the mean yielding of a string, and threads that are together as long as a chain
- A rope without tones, and a series that is useful though it never converges
:::
