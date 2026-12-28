title: Heat and waves
question: What can one still tell of the beginning?
design: heat-wave
needs: derivatives and integrals, partial derivatives, integration by parts, the area under the bell curve, that the outflow through a border is the total of what is produced inside
colour: #a62b4b
form: chapters

# A plucked string
@ What does a string do after it is let go?

A guitar string lies between two walls. Somebody pulls it aside at one point, so that it has the shape of a triangle, and lets it go. You were not in the room. You come in a moment later and see the string move.

:::try guess
Can you find out where it was plucked? And if you come in an hour later, supposing that nothing slows the string down? Draw what you expect the string to look like after a quarter of a full swing.
+++ Ours
Nearly everybody draws a smaller triangle, with the tip at the same place. We did so too. It is wrong, and what the string really does makes the question easy to answer.
:::

First we need the law of its motion. Let $u(x, t)$ say how far the string stands out at the place $x$ at the time $t$. We only look at small shapes. Each piece of the string is pulled from both sides, and where the string is straight the two pulls cancel. Where it is bent, a force is left over, and it is a multiple of $u_{xx}$. Mass times acceleration is force. So $u_{tt}$ is a multiple of $u_{xx}$ as well, and we choose the unit of time such that the multiple is $1$:
$$u_{tt} = u_{xx} .$$

Which motions does this allow? Take any shape $B$ and let it run to the right with the speed $1$, without changing it: $u = B(x - t)$. Two derivatives in $t$ give $B''$, and two in $x$ give the same. So every shape may run, to the right or to the left, and the sum of two such motions is a motion too. The surprise is that there is nothing else.

:::try nothingelse
Let $u$ satisfy $u_{tt} = u_{xx}$ on an endless string. Show that $u(x, t) = A(x + t) + B(x - t)$ for two functions $A$ and $B$.
+++ A hint
Look at $v = u_t + u_x$. How does it change if one walks to the left with the speed $1$?
+++ Ours
We have $v_t - v_x = u_{tt} + u_{xt} - u_{tx} - u_{xx} = 0$. So $v$ does not change along a line on which $x + t$ is fixed, and $u_t + u_x = 2a(x + t)$ for some function $a$. In the same way $u_t - u_x = 2b(x - t)$. Add and subtract:
$$u_t = a(x+t) + b(x-t), \qquad u_x = a(x+t) - b(x-t) .$$
Let $A$ be a function with the derivative $a$, and $B$ one with the derivative $-b$. Then $A(x + t) + B(x - t)$ has the same two derivatives as $u$, so it differs from $u$ by a constant, which we put into $A$.
:::

For a string that is plucked and let go from rest, both halves are alike. If $F$ is the shape at the beginning, then
$$u(x, t) = \frac{F(x + t) + F(x - t)}2 .$$
Two copies of half the height run away from each other. We use this formula also when $F$ has a corner. There $u_{xx}$ makes no sense, but running does.

Our string has only the length $1$, and it is held at $0$ and at $1$. The formula wants to know $F$ at places far beyond the walls. Who tells it?

:::try walls
The string does not move at $0$ and at $1$. What does this say about $F$ outside of the string?
+++ A hint
Put $x = 0$ into the formula, and then $x = 1$.
+++ Ours
At $x = 0$ we get $F(t) + F(-t) = 0$, so $F(-s) = -F(s)$. At $x = 1$ we get $F(1 + t) = -F(1 - t) = F(t - 1)$, so $F(s + 2) = F(s)$. The walls leave no choice. Beyond a wall the shape goes on, turned by half a turn around the point where the string is held, and after the length $2$ everything repeats itself.
:::

So a shape that comes to a wall comes back upside down. Now we can let the triangle go.

:::piece pluck
:::

*Move the point of the pluck, and then let the time run.* The two faint lines are the two halves that run apart. The string is their sum.

The triangle does not shrink. Two corners eat it from the inside, and between them the string is straight. Outside of them nothing has happened yet, because no news has arrived there.

:::try flat
The string is plucked at $a$ by the height $1$. Between the two corners, what slope does the string have, and how fast does it move? What does a single point of the string do in the course of time?
+++ A hint
To the left of $a$ the shape $F$ has the slope $\frac1a$, and to the right $-\frac1{1 - a}$. Between the corners $x + t$ is on the right of $a$ and $x - t$ is on the left.
+++ Ours
The slope is the mean of the two, $\frac12\left(\frac1a - \frac1{1 - a}\right) = \frac{1 - 2a}{2a(1 - a)}$. The speed is
$$\frac{F'(x + t) - F'(x - t)}2 = -\frac12\left(\frac1{1 - a} + \frac1a\right) = -\frac1{2a(1 - a)} .$$
It is the same for all points between the corners. The slope $F'$ takes only the two values $\frac1a$ and $-\frac1{1 - a}$, beyond the walls too. So each point of the string only ever does two things. It stands still, or it moves up or down with this one speed.
:::

:::try speed
Somebody plucks the string by the height $1$, and you do not see where. Later you look at one single point while it moves, and its speed is $\frac94$. Where was the string plucked?
+++ Ours
$\frac1{2a(1 - a)} = \frac94$ gives $a(1 - a) = \frac29$, so $a = \frac13$ or $a = \frac23$. One glance at one point leaves two places, and they are mirror images of each other.
:::

And an hour later? Look at the string after the time $1$. From $F(s + 2) = F(s)$ we get $F(x + 1) = F(x - 1) = -F(1 - x)$, and also $F(x - 1) = -F(1 - x)$. So
$$u(x, 1) = -F(1 - x) .$$
The string is a triangle again, upside down, with the tip at the mirrored place. After the time $2$ it is exactly as in the beginning, and this goes on for ever. *This string forgets nothing.*

:::try photo
But look what happens if the string is plucked in the middle. A photograph is taken at the time $\frac12$. What does it show? What must be added to the photograph so that one can find the beginning?
+++ A hint
For the triangle with the tip in the middle, $F(1 - s) = F(s)$. What is $F(s + 1)$?
+++ Ours
$F(s + 1) = F(s - 1) = -F(1 - s) = -F(s)$. So $F\left(x + \frac12\right) = -F\left(x - \frac12\right)$, and $u\left(x, \frac12\right) = 0$ everywhere. The photograph shows a straight string, as if nothing had ever happened. All that is left is in the *speed*. If one knows the shape and the speed at some moment, one knows $u_t + u_x$ and $u_t - u_x$, and with them both running shapes, at all times before and after.
:::

:::answer 0
A first answer, however rough. **What can one still tell of the beginning?** You come late, and you see what is there now. When does the present still hold everything, and what could make it forget?
:::

# One ear
@ How much does one place of the string know?

You will not see the whole string. Perhaps you can only watch one point, or feel it with a finger. Musicians know that a finger can ask a string a question.

Pluck a string exactly in the middle, and then touch it there lightly. In our model it falls silent. Pluck it near one end and touch it in the middle in the same way, and it goes on singing, an octave higher. In both cases the finger lies at the same place. So it must learn something about the pluck.

A finger that touches the string at $\frac12$ slows down whatever moves there. What does not move at $\frac12$ is not hurt by it. So we split the shape into a part that leaves this point at rest and another part.

:::try split
Let $F$ be a shape as above, with $F(-s) = -F(s)$ and $F(s + 2) = F(s)$. Let $G(s) = \frac12\left(F(s) + F(s + 1)\right)$. Show that a string that starts in the shape $G$ stands still at $\frac12$ for ever. What is $G$ if the string was plucked in the middle?
+++ A hint
$G(s + 1) = G(s)$. Together with $G(-s) = -G(s)$ this says something about $G\left(\frac12 + t\right)$ and $G\left(\frac12 - t\right)$.
+++ Ours
$G\left(\frac12 - t\right) = -G\left(t - \frac12\right) = -G\left(t + \frac12\right)$, where the last step uses $G(s + 1) = G(s)$. So the height at $\frac12$, which is half the sum of the two, is $0$ at all times.

If the string was plucked in the middle, $F(s + 1) = -F(s)$, as we have seen, and $G = 0$. There is no part that the finger spares.
:::

This works for every number of parts. A finger at $\frac1m$ spares the mean of $m$ shifted copies,
$$G(s) = \frac1m\sum_{k=0}^{m-1}F\left(s + \tfrac{2k}m\right),$$
because this shape repeats itself after $\frac2m$ and therefore stands still at $\frac1m$, and at $\frac2m$, $\frac3m$ and so on. The rest $F - G$ has nothing in it that the finger would spare: if one takes the mean of its shifted copies, one gets $0$. We suppose that the finger takes all of it away.

:::piece finger
:::

*Pluck somewhere, and put the finger at a half, a third, a quarter or a fifth of the string.* Look for the plucks that leave nothing.

:::try silence
For which places $a$ of the pluck does a finger at $\frac1m$ make the string silent? You need no calculation with waves, only the corners.
+++ A hint
In the length from $-1$ to $1$ the shape $F$ has two corners, at $a$ and at $-a$. At $a$ the slope falls by some amount, and at $-a$ it rises by the same amount.
+++ Another hint
The mean $G$ has corners at $a$ and $-a$, shifted by all multiples of $\frac2m$. When do they cancel?
+++ Ours
The corners cancel if $-a$, shifted by some multiple of $\frac2m$, falls on $a$. This means that $2a$ is a multiple of $\frac2m$, so that $a$ is a multiple of $\frac1m$. Then $G$ consists of straight pieces and has no corner, so it is one straight line. It repeats itself, so it is constant, and because of $G(-s) = -G(s)$ it is $0$.

In all other cases a corner is left, and $G$ is not $0$. So the finger at $\frac1m$ silences the string exactly if it was plucked at one of the places $\frac1m, \frac2m, \dots, \frac{m-1}m$.
:::

So a finger can tell whether the string was plucked at a third. But it only answers yes or no, and it destroys what it asks. Let us be gentler, and only watch. At the place $x_0$ we write down the height at all times:
$$h(t) = \frac{F(x_0 + t) + F(x_0 - t)}2 .$$

The watcher at the middle has a blind spot. Add to any shape one that stands still there, for example two bellies, one up and one down, with $F(s) = \sin2\pi s$. From the middle nobody sees the difference.

At $\frac13$ a shape with three bellies stands still, and at $\frac25$ one with five. It looks as if each place had its blind spot. But this is so only for fractions.

:::law One place that knows everything
A string starts from rest with a continuous shape. If $x_0$ is irrational, the height at $x_0$, followed for all time, determines the whole beginning. If $x_0 = \frac pq$ in lowest terms, it does not: one can add any shape that also repeats itself after the length $\frac2q$, and there are such shapes besides $0$.
:::

:::try irrational
Prove it. Suppose that two beginnings give the same heights at $x_0$, and look at their difference $F$.
+++ A hint
Then $F(x_0 + t) = -F(x_0 - t)$ for all $t$. Use $F(-s) = -F(s)$ to find a new length after which $F$ repeats itself.
+++ Another hint
Now $F$ repeats itself after $2$ and after $2x_0$. Find very small lengths of this kind.
+++ Ours
$F(x_0 + t) = -F(x_0 - t) = F(t - x_0)$, so $F$ repeats itself after the length $2x_0$. It also does so after $2$, and therefore after every length $2kx_0 - 2l$ with whole numbers $k$ and $l$.

*If $x_0$ is irrational*, the remainders of $2x_0, 4x_0, 6x_0, \dots$ after division by $2$ are all different. Infinitely many different numbers between $0$ and $2$ cannot keep a distance from each other, so there are two whose difference is positive and as small as we like. This difference is again a length after which $F$ repeats itself. A continuous function that repeats itself after arbitrarily small steps is constant. And $F(0) = 0$. So the two beginnings were the same.

*If $x_0 = \frac pq$*, choose whole numbers with $kp - lq = 1$. Then $2kx_0 - 2l = \frac2q$ is one of the lengths. In the other direction, let $F$ have the two properties of the walls and repeat itself after $\frac2q$. Then it does so after $2x_0$ as well, and the calculation can be read backwards: the height at $x_0$ is always $0$.
:::

This is more than one might have hoped for. One dot on the string, if it is well chosen, tells the whole shape. It needs the time $1$. After that $h$ runs back through the same values and tells nothing new, for $h(2 - t) = h(t)$. But the word "irrational" is a warning. No ruler can tell whether a place is irrational. Close to every place there is a fraction, and there some shape hardly moves. So a real watcher can be sure of the rough features of the beginning, and less and less of the fine ones.

# A clap
@ Why does a sound come to an end?

Now we leave the string and go out into the open. Clap your hands once on a wide field. A friend who stands $340$ metres away hears nothing for about a second. Then they hear one short clap, and then nothing.

Is this obvious? Throw a stone into a pond. Behind the first ring there come others, and the water does not become smooth as soon as the first ring has passed. Water has laws of its own, since long waves on it run faster than short ones, so the pond proves nothing. But the doubt is right. What would beings hear who live in a plane, if one of them claps?

Let $u$ be the difference between the pressure and its usual value. For sounds that are not too loud, physics gives the law of the string, with one term for each direction of space:
$$u_{tt} = \Delta u, \qquad \Delta u = u_{xx} + u_{yy} + u_{zz} .$$
Again we measure time such that sound has the speed $1$. A clap is a *push*. At the time $0$ the pressure is as usual, but in a small region it is just growing, at the rate $g$. So $u = 0$ and $u_t = g$ at the beginning.

:::try line
Begin with beings who live on a line. How does $u_{tt} = u_{xx}$ answer a push $g$? Take $g = 1$ between $-1$ and $1$ and $g = 0$ elsewhere. What does a friend at the place $3$ notice?
+++ A hint
In $u = A(x + t) + B(x - t)$ we need $A + B = 0$ and $A' - B' = g$.
+++ Ours
So $A' = \frac g2$ and $B = -A$, and
$$u(x, t) = \frac12\int_{x - t}^{x + t}g(s)\,ds .$$
Until the time $2$ the friend notices nothing. Then the pressure rises, and at the time $4$ it has the value $1$. There it stays for ever. On a line a push does not end at all.
:::

In space everything depends on three directions, and this looks much harder. But a listener stands at one point and does not ask for directions. So we collect only what matters there. Put the listener at the origin, and let $m(r, t)$ be the mean of $u$ over the sphere of radius $r$ around them.

What flows out through this sphere is what is produced inside. For the slopes of $u$ this says $4\pi r^2\,m_r = \int\Delta u$, taken over the ball. We may write $u_{tt}$ in place of $\Delta u$ and sum the ball up in thin shells:
$$r^2m_r = \int_0^rs^2\,m_{tt}(s, t)\,ds, \qquad\text{so}\qquad (r^2m_r)_r = r^2\,m_{tt} .$$

:::try radius
This is nearly the law of a string, but the factors $r^2$ are in the way. They come from the size of the spheres. Show that $w = r\,m$ satisfies $w_{tt} = w_{rr}$.
+++ Ours
$(r^2m_r)_r = r^2m_{rr} + 2rm_r$, and $w_{rr} = (m + rm_r)_r = 2m_r + rm_{rr}$. So the first is $r$ times the second. This gives $r\,w_{rr} = r^2m_{tt} = r\,w_{tt}$, and we divide by $r$.
:::

*The radius times the mean moves like a string.* At $r = 0$ this string is held, because $r\,m$ is $0$ there. So the listener sits at a wall, and we know what a wall does.

:::try slope
The string $w$ starts at rest in the shape $0$ and gets the push $r\,\bar g(r)$, where $\bar g(r)$ is the mean of $g$ over the sphere of radius $r$. What does the listener hear? They hear $m$ at $r = 0$.
+++ A hint
Since $w_r = m + rm_r$, what they hear is the *slope* of $w$ at the wall. Continue the push beyond the wall as before, by $G(-r) = -G(r)$.
+++ Ours
With $G(r) = r\,\bar g(r)$ for $r \ge 0$ we get $w(r, t) = \frac12\int_{r - t}^{r + t}G(s)\,ds$. Its slope in $r$ at $r = 0$ is $\frac12\left(G(t) - G(-t)\right) = G(t)$. So the listener hears $t\,\bar g(t)$.
:::

The integral has gone. On the line the listener feels everything that lies nearer than $t$. In space they feel only what lies *exactly* at the distance $t$.

:::law A clap ends
Let $g$ be smooth. The sound that starts in space with $u = 0$ and $u_t = g$ is, at each place $x$ and each time $t > 0$, the number $t$ times the mean of $g$ over the sphere around $x$ with the radius $t$. If $g$ is $0$ outside of a ball with the radius $\varrho$, there is silence at $x$ as soon as this sphere has passed the ball.
:::

What a listener hears now has left its place exactly the time $t$ ago. When the sphere has passed the hands that clapped, nothing can come any more.

:::try ball
Somebody claps in a ball of radius $1$, with $g = 1$ inside and $0$ outside. (We use the formula also for this push, though it jumps.) A friend listens at the distance $d > 1$. What do they hear, and what of the clap can they find out from it? A cap of height $h$ on a sphere of radius $t$ has the area $2\pi th$.
+++ A hint
The sphere of radius $t$ around the friend meets the ball in a cap. The rim of the cap has the distance $t$ from the friend and $1$ from the middle of the ball. How far is its plane from the friend?
+++ Ours
If the plane of the rim has the distance $q$ from the friend, then $t^2 - q^2 = 1 - (d - q)^2$, so $q = \frac{t^2 + d^2 - 1}{2d}$. The cap has the height $h = t - q$. The mean of $g$ is $\frac{2\pi th}{4\pi t^2} = \frac h{2t}$, so the friend hears
$$\frac h2 = \frac{2dt - t^2 - d^2 + 1}{4d} = \frac{1 - (t - d)^2}{4d}$$
from $t = d - 1$ to $t = d + 1$, and nothing before and after. It is one arch of a parabola. The length of the sound tells the size of the ball, and the middle of the sound tells the distance. *At every distance it is the same arch*, only lower.
:::

:::try clock
The friend does not know when the clap happened, and not how strong it was. What can they still find out?
+++ Ours
If the ball has the radius $\varrho$ and the strength $g_0$, the arch is $\frac{g_0}{4d}\left(\varrho^2 - (t - d)^2\right)$. Its length is $2\varrho$, so they know the size. But only the quotient $\frac{g_0}d$ appears in the height. A strong clap far away and a weak one near by give exactly the same sound. No ear, however good, can tell them apart from this one sound.
:::

And the beings in the plane? A plane can be put into space. Imagine a sound that is the same all along each vertical line. It moves by the law of space, and yet it is a sound of the plane. The clap in the disc becomes a clap in an endless column. Now the sphere around the listener never gets past the column. It always cuts it, further and further up and down.

:::piece clap
:::

*Three friends at the same distance from the same clap, one on a line, one in a plane and one in space.* Change the distance.

:::try plane
Find out how the sound in the plane dies away. The sphere of radius $t$ has two pieces over a small patch of the plane with the area $\sigma$, if this patch is at the distance $s < t$ from the listener.
+++ A hint
The sphere is slanted over the patch. A piece of it is larger than its shadow by the factor $\frac t{\sqrt{t^2 - s^2}}$.
+++ Ours
The two pieces have the area $\frac{2t\sigma}{\sqrt{t^2 - s^2}}$. Divide by $4\pi t^2$ and multiply by $t$. So the patch contributes $\frac{\sigma}{2\pi\sqrt{t^2 - s^2}}$, for all $t > s$. For the disc of radius $1$ and a long time $t$ this gives about $\frac{\pi}{2\pi t} = \frac1{2t}$. It becomes quieter and quieter, and it is never over.
:::

A listener in the plane hears at each moment a mixture of all pushes that were nearer than $t$. In space the past leaves in good order, each moment after the other, and behind it there is silence. This is why one can hear two words one after the other.

:::try dimension
Does the trick with the radius work in other dimensions? In dimension $n$ the spheres grow like $r^{n-1}$, and the means satisfy $m_{tt} = m_{rr} + \frac{n-1}rm_r$. For which $n$ is there a power $k$ such that $r^km$ satisfies the law of the string for all such $m$?
+++ Ours
$(r^km)_{rr} = r^k\left(m_{rr} + \frac{2k}rm_r + \frac{k(k-1)}{r^2}m\right)$. So we need $2k = n - 1$ and $k(k - 1) = 0$. This gives $k = 0$ with $n = 1$, or $k = 1$ with $n = 3$. Apart from the line itself, the trick belongs to three dimensions alone.
:::

:::answer 1
Answer again. **What can one still tell of the beginning?** You know a string that comes home, a place that knows everything, and a sound that leaves. What does the friend on the field know of the clap, before, during and after?
:::

# A warm spot
@ How old is it?

A long iron rod is heated for a moment at one point. One centimetre away from this point it is warmest after about two seconds. When is it warmest ten centimetres away? Make a guess before you read on.

Not after twenty seconds. It takes more than three and a half minutes, and the reason can be seen without solving anything.

Let $u(x, t)$ be the temperature. Heat flows from warm to cold, and the more the steeper the temperature falls, so the flow to the right is a multiple of $-u_x$. A short piece becomes warmer if more flows in than out. So $u_t$ is a multiple of $u_{xx}$, and again we choose the unit of time such that the multiple is $1$:
$$u_t = u_{xx} .$$
This is the law of the string with one dot less. (For iron one square centimetre has to be divided by $0.23$ square centimetres per second. So if we measure lengths in centimetres, our unit of time is about $4.3$ seconds.)

:::try lens
Let $u$ be a solution, and look at it through a lens: $v(x, t) = u(\lambda x, \mu t)$. For which $\mu$ is $v$ a solution too? What follows for the ten centimetres?
+++ Ours
$v_t = \mu u_t$ and $v_{xx} = \lambda^2u_{xx}$, so we need $\mu = \lambda^2$. If all lengths are ten times as large, all times are *a hundred* times as large. Heat that starts at one point looks the same through every lens, as a point has no size. So a hundred times two seconds have to pass.
:::

What shape does the heat from one point have? The lens tells how it must look: a width that grows like $\sqrt t$, and a height that falls like $\frac1{\sqrt t}$, because the total does not change.

:::try bell
Try $u = \frac1{\sqrt t}\,\varphi(s)$ with $s = \frac x{\sqrt t}$. Find $\varphi$, if it is the same on both sides and the total amount of heat is $1$. When is it warmest at the distance $x$?
+++ A hint
You will find $\varphi'' = -\frac12(\varphi + s\varphi')$. The right side is the derivative of a product.
+++ Ours
$u_t = -\frac12t^{-3/2}(\varphi + s\varphi')$ and $u_{xx} = t^{-3/2}\varphi''$. So $\varphi' + \frac12s\varphi$ is constant, and at $s = 0$ it is $0$ because of the symmetry. From $\varphi' = -\frac s2\varphi$ we get a bell, and as $\int e^{-z^2}dz = \sqrt\pi$ over the whole line, it is
$$K_t(x) = \frac1{\sqrt{4\pi t}}\,e^{-x^2/(4t)} .$$
At a fixed $x$ its logarithm has the derivative $-\frac1{2t} + \frac{x^2}{4t^2}$ in $t$. It is positive before $t = \frac{x^2}2$ and negative after it. So it is warmest at $t = \frac{x^2}2$. For one centimetre this is half a unit, or $2.2$ seconds.
:::

Any other start $f$ can be seen as heat $f(y)\,dy$ at each point $y$. Each of these points sends out its bell, and the bells add up:
$$u(x, t) = \int_{-\infty}^\infty K_t(x - y)\,f(y)\,dy .$$
A moment after the start all corners are gone. Nothing runs here. Heat *spreads*, and each temperature is a mean over everything there was, with the near places counting more.

Now take two rods. The first gets its heat at the point $0$. The second gets the same amount, but half of it at $-1$ and half at $1$.

:::piece twins
:::

*Let the time run.* The heights are always drawn to fit the picture.

:::try twins
In the middle, what is the quotient of the two temperatures? When does it come within one part in a hundred of $1$?
+++ Ours
The second rod has $\frac12K_t(1) + \frac12K_t(-1) = K_t(1)$ in the middle, and the first has $K_t(0)$. The quotient is $e^{-1/(4t)}$. At $t = 25$ it is $0.990$, and for iron this is less than two minutes after the start.
:::

:::try valley
At first the second rod has two warmest points with a valley between them. At $t = \frac12$ two things happen at the same moment: the valley disappears, and the middle is as warm as it will ever be. Is this an accident?
+++ Ours
As long as there is a valley in the middle, $u_{xx} > 0$ there, and when it has become a hilltop, $u_{xx} < 0$. In between it is $0$. But $u_t = u_{xx}$. So the middle becomes warmer as long as it is a valley and cooler when it is a hilltop, and it is warmest at the moment when the one turns into the other.
:::

So heat forgets. But some things it cannot forget. The total amount $M = \int u\,dx$ never changes. How about the centre of the heat, $c = \frac1M\int x\,u\,dx$, and its spread, $V = \frac1M\int(x - c)^2u\,dx$?

:::try moments
Let the start be $0$ outside of some interval and nowhere negative, with $M > 0$. How do $c$ and $V$ change with time?
+++ A hint
Write $u_{xx}$ for $u_t$ under the integral and integrate by parts twice. Far out $u$ and its derivatives are so small that no boundary terms remain.
+++ Ours
The derivative of $\int x\,u$ is $\int x\,u_{xx} = \int x''\,u = 0$, so the centre stays where it is. The derivative of $\int(x - c)^2u$ is $\int\left((x - c)^2\right)''u = 2M$. So $V$ grows by exactly $2$ in each unit of time:
$$V(t) = V(0) + 2t .$$
:::

So a warm spot carries a clock.

:::law The age of a warm spot
Let heat of a positive total amount start inside of some interval, nowhere negative, on an endless rod. If its spread is $V$ now, the start was at most $\frac V2$ units of time ago. It was exactly $\frac V2$ ago if all heat came from one point.
:::

The proof is one line: $V(0) \ge 0$, because it is a mean of squares. A spread cannot have been negative. One does not know when the spot began, but one knows a time before which it cannot have begun.

In the $1860$s William Thomson, who later became Lord Kelvin, read the age of the Earth from its heat in a similar way. In mines it becomes warmer by about one degree Fahrenheit for every $50$ feet of depth. He supposed that the Earth was once molten rock at $7000$ degrees all the way through, that its surface has been cold ever since, and that nothing but this flow of heat happens inside.

:::try kelvin
A half line $x \ge 0$ has the temperature $V_0$ at the start, and from then on its end is kept at $0$. How steep is the temperature at the end after the time $t$? If heat spreads in rock by $400$ square feet in a year, how old is the Earth?
+++ A hint
Continue the start by $-V_0$ for $x < 0$. Then the end stays at $0$ by itself. The slope of this start is $0$ everywhere, except for a jump by $2V_0$ at one point.
+++ Another hint
The slope $u_x$ satisfies the same law. So it is a bell.
+++ Ours
The slope at the end is $2V_0K_t(0) = \frac{V_0}{\sqrt{\pi t}}$. With $400$ square feet per year in place of $1$ it is $\frac{V_0}{\sqrt{400\pi t}}$. Put this equal to $\frac1{50}$ and $V_0 = 7000$:
$$t = \frac{(7000 \cdot 50)^2}{400\pi} \approx 97.5 \text{ million years.}$$
Thomson wrote $98$ million. As he was not sure of the numbers for rock, he allowed everything between $20$ and $400$ million years.
:::

Today we know from radioactive decay in rocks that the Earth is about $4.5$ billion years old. What was wrong? Not the mathematics. In $1895$ his former assistant John Perry pointed out that heat may travel much more easily deep inside, if the inside is partly fluid, and then the same slope belongs to a much greater age. A few years later it was found that radioactive rock makes heat of its own. The present tells the beginning only to those who know the law in between.

How much is left of the *shape* of a start, after the total and the centre are known?

:::law What a warm spot forgets
Let a start $f \ge 0$ be continuous and $0$ outside of some interval, with the total $M > 0$, the centre $c$ and the spread $V$. Compare its temperature with that of the amount $M$ started at the point $c$. At each place the two differ by at most $\frac V{4t}$ of the highest temperature of the single bell at that time.
:::

:::try taylor
Prove it. In the difference $\int\left(K_t(x - y) - K_t(x - c)\right)f(y)\,dy$, what is $K_t(x - y)$ to the first order in $y - c$?
+++ A hint
The term of the first order drops out. So you need the largest size of $K_t''$.
+++ Another hint
$K_t'' = K_t \cdot \left(\frac{x^2}{4t^2} - \frac1{2t}\right)$. Write $s = \frac{x^2}{4t}$.
+++ Ours
By Taylor $K_t(x - y) = K_t(x - c) - (y - c)K_t'(x - c) + R$ with $|R| \le \frac{(y - c)^2}2\max|K_t''|$. The middle term gives $0$ after the integration, as $c$ is the centre. So the difference is at most $\frac{MV}2\max|K_t''|$.

We have $|K_t''| = \frac{K_t(0)}{2t}\,|2s - 1|\,e^{-s}$. At $s = 0$ the last two factors give $1$. For larger $s$ they fall to $0$, rise again up to $2e^{-3/2} < \frac12$ at $s = \frac32$, and fall. So the maximum of $|K_t''|$ is $\frac{K_t(0)}{2t}$, and the difference is at most $\frac V{4t} \cdot M\,K_t(0)$.
:::

For the two rods $V = 1$, and at $t = 25$ the bound is $\frac1{100}$, just what we have found in the middle. Three numbers are all that one can see after a while: how much, where, and at most how long ago.

# The temperature yesterday
@ Is it gone, or can one only not see it?

After two minutes no ordinary thermometer can tell the two rods apart. Is the difference really gone? Or is it still there, too small to be seen?

We take a rod of length $1$ whose two ends lie on ice, so that $u = 0$ there at all times. Along the rod nothing gets in or out. (An iron rod of one metre then has a unit of time of about twelve hours.)

:::try wavy
Which starts keep their shape and only become smaller? How fast do they fall?
+++ A hint
Look for $u = h(t)\,f(x)$ with $f(0) = f(1) = 0$.
+++ Ours
The shape $\sin n\pi x$ with $n = 1, 2, 3, \dots$ has the second derivative $-n^2\pi^2\sin n\pi x$. So
$$u = e^{-n^2\pi^2t}\sin n\pi x$$
is a solution. A shape with ten waves dies a hundred times as fast as the one with a single wave: at $t = 0.1$ the single wave has kept $37$ per cent, and the ten waves have kept about $10^{-43}$ of its height.
:::

Every temperature on the rod is a mixture of such waves. To go back in time one has to enlarge each share by $e^{n^2\pi^2t}$, and with it every error of the thermometer.

:::piece back
:::

*A start is chosen, some time passes, and the temperatures are read with the thermometer.* Then we calculate backwards, with as many waves as you like. With few waves the picture is blurred, and with too many it goes mad.

Suppose that somebody has a perfect thermometer. Could it happen that two different beginnings give exactly the same temperatures from some moment on? For the difference of two such temperatures we look at its size $E(t) = \int_0^1u(x, t)^2\,dx$.

:::try convex
Show that $E'(t) = -2\int u_x^2$ and $E''(t) = 4\int u_{xx}^2$, for a solution that is $0$ at both ends. Then compare $(E')^2$ with $E \cdot E''$.
+++ A hint
At the ends $u = 0$ at all times. So $u_t = 0$ there, and therefore also $u_{xx} = 0$.
+++ Another hint
$\int u_x^2 = -\int u\,u_{xx}$, and the square of an integral of a product is at most the product of the integrals of the two squares.
+++ Ours
$E' = 2\int u\,u_t = 2\int u\,u_{xx} = -2\int u_x^2$, and the boundary terms are $0$. Once more:
$$E'' = -4\int u_xu_{xt} = 4\int u_{xx}u_t = 4\int u_{xx}^2,$$
where the boundary terms $u_xu_t$ are $0$. Now
$$(E')^2 = 4\left(\int u\,u_{xx}\right)^2 \le 4\int u^2\int u_{xx}^2 = E \cdot E'' .$$
:::

Wherever $E > 0$, this says $(\ln E)'' = \frac{E''E - (E')^2}{E^2} \ge 0$. *The logarithm of the size is a convex curve.* It may fall, but it falls less and less steeply. And a convex curve stays above each of its tangents, so it cannot fall to minus infinity in a finite time.

:::law Between yesterday and today
Let $u$ be the difference of two temperatures on the rod, both with the ends on ice, and let $E(t) = \int_0^1u^2\,dx$. If the two are different at some moment, they are different at every later moment. And for $0 \le t \le T$
$$E(t) \le E(0)^{1 - t/T}\,E(T)^{t/T} .$$
:::

:::try chord
Derive both statements from the convexity.
+++ Ours
Suppose that $E(t_0) > 0$, and that $E$ becomes $0$ for the first time at some $t_1 > t_0$. Between $t_0$ and $t_1$ the curve $\ln E$ is convex, so it stays above the tangent at a point in between. There $E$ stays above a positive number, and it cannot reach $0$ at $t_1$. So this does not happen.

If $E > 0$ up to $T$, the convex curve $\ln E$ lies below its chord from $0$ to $T$: $\ln E(t) \le \left(1 - \frac tT\right)\ln E(0) + \frac tT\ln E(T)$. This is the formula. If $E$ is $0$ at some time, then it is $0$ at every other time $t > 0$ too, and the formula holds as well.
:::

So nothing is lost, in the strict sense. *The present contains the whole past.* But the formula also says how badly we can read it.

:::try yesterday
You know that the temperatures of the beginning were between $0$ and $100$ degrees. You measure the temperatures at the time $T$ so well that two possible pasts agree there up to $0.01$ degrees. How far can they differ at the time $\frac T2$, at $\frac T4$, and at the beginning? Take $\sqrt E$ as the size of a difference.
+++ Ours
At the beginning $\sqrt{E(0)} \le 100$, and $\sqrt{E(T)} \le 0.01$. So at $\frac T2$ the difference has at most the size $\sqrt{100 \cdot 0.01} = 1$ degree. At $\frac T4$ it is at most $100^{3/4} \cdot 0.01^{1/4} = 10$ degrees. And for the beginning itself we get only $100$ degrees, which we knew before.

So one can tell the second half of the past quite well, whatever $T$ is. The nearer one comes to the beginning, the less one can say.
:::

And the bound is not too cautious. For $u = e^{-n^2\pi^2t}\sin n\pi x$ we have $E(t) = \frac12e^{-2n^2\pi^2t}$, whose logarithm is a straight line. So the formula holds with an equality sign for every $n$, and it cannot be improved.

Heat and the plucked string are both without loss, but in different ways. The string gives everything back by itself. Heat keeps everything and shows only a part of it.

:::answer 2
Answer once more. **What can one still tell of the beginning?** Now you have to distinguish what is there from what can be read. What does a warm spot show, what does it hide, and what would you need to know in order to trust the answer?
:::

# At rest
@ What does the border decide?

The rod with its ends on ice will finally be cold everywhere. All that was special about its start becomes smaller and smaller, and in the end only the border counts. Let us look at a border that says more than ice.

A square iron plate is kept at $100$ degrees along one side and at $0$ degrees along the other three. After a while the temperatures do not change any more.

:::try square
What is the temperature in the middle? You do not have to solve an equation, if you take four such plates.
+++ A hint
Turn the plate by a quarter, by a half, by three quarters, and add the four temperatures.
+++ Ours
In the sum each side has $100$ degrees once and $0$ degrees three times. So the whole border is at $100$ degrees, and then the inside is at $100$ too. The middle stays in its place when the plate is turned, so it has the same temperature in all four. It is $25$ degrees.
:::

For a triangle with equal sides it is $33\frac13$ degrees, and for a cube with one hot face $16\frac23$. But we have used something without saying it: that the border leaves *only one* state of rest. We must find out what rest means.

In a plate $u_t = u_{xx} + u_{yy}$, so at rest $\Delta u = 0$. Put this into what flows through a circle: $2\pi r\,m_r = \int\Delta u = 0$. So the mean over a circle does not depend on its radius, and for small circles it is the temperature in the centre.
*At rest each temperature is the mean over every circle around it that lies in the plate with its inside.*

:::try maximum
Let $u$ be continuous on a bounded plate with its border and have this property. Show that nowhere inside it is warmer than at the warmest point of the border. Why does the border leave only one state of rest?
+++ A hint
Suppose that the highest temperature $M$ is taken at a point inside. Take the largest circle around it that fits into the plate.
+++ Ours
If $u = M$ in the centre, the mean over the circle is $M$, and no value on it is larger. So all of them are $M$. The largest circle that fits touches the border, and so $M$ is also taken there. In the same way it is nowhere colder than at the coldest point of the border.

If two states of rest have the same border, their difference has the property too and is $0$ on the border. So it is $0$ everywhere.
:::

At the corners of the square $0$ and $100$ degrees meet, and there the temperature is not continuous. Does a single point matter?

:::try needle
Let $v$ be the difference of two states of rest that are bounded and agree on the border, with the exception of finitely many points $p_1, \dots, p_k$ of the border, where we know nothing. Show that $v = 0$. You may use that $\ln\frac1{|z - p|}$ is at rest away from $p$.
+++ A hint
Let $D$ be larger than the plate is wide. Compare $v$ with $\varepsilon\sum_i\ln\frac D{|z - p_i|}$.
+++ Ours
The sum $S = \sum_i\ln\frac D{|z - p_i|}$ is positive in the plate, and near each $p_i$ it grows beyond all bounds. Cut small discs around the points $p_i$ out of the plate, so small that $\varepsilon S$ is larger than the bound for $|v|$ on their rims. On the border of what is left $v - \varepsilon S \le 0$, so it is so inside. This holds for all small discs, so $v \le \varepsilon S$ everywhere in the plate, for each $\varepsilon > 0$. Therefore $v \le 0$. The same is true for $-v$.
:::

A point of the border is too small to be heard. In the plane one can hold the tip of a hot needle to a point of the border, and the state of rest does not notice it.

What does the inside look like, if one knows the border? For a round plate there is an answer that one can draw with a ruler. Let an arc of the rim be at $100$ degrees and the rest at $0$.

:::piece shadow
:::

*Move the point.* Through it run two lines from the ends of the hot arc to the other side of the rim. They cut out a second arc. Compare its length with the temperature.

:::law The shadow of the hot arc
Let an arc of the rim of a round plate be kept at $100$ degrees and the rest at $0$. Project the arc through the point $z$ onto the opposite side of the rim. The temperature at $z$ is $100$ degrees times the part of the rim that is covered by this shadow.
:::

:::try chords
Prove it. Let $\alpha$ be the length of the hot arc and $\alpha'$ that of its shadow, on a circle of radius $1$, and let $\theta$ be the angle at which one sees the hot arc from $z$.
+++ A hint
How do $\theta$, $\alpha$ and $\alpha'$ belong together? An angle on the rim is half of the arc that it sees.
+++ Another hint
The angle at which one sees a fixed direction from the point $a$ is $\arctan\frac{y - a_2}{x - a_1}$, up to a constant. Is this function at rest?
+++ Ours
Let $a$ and $b$ be the ends of the hot arc and $a'$ and $b'$ those of the shadow. In the triangle $a$, $z$, $b'$ the angles at $b'$ and at $a$ sit on the rim, and they are $\frac\alpha2$ and $\frac{\alpha'}2$. The angle $\theta$ is the outer angle at $z$, so it is their sum. (If $\theta$ is larger than $\pi$, do this for the cold arc and its shadow, which are the rest of the rim. If $\theta = \pi$, then $z$ lies on the line from $a$ to $b$. So $a' = b$ and $b' = a$, and the two arcs together are the whole rim: $\alpha + \alpha' = 2\pi$.) So $\theta = \frac{\alpha + \alpha'}2$, and therefore $\frac{\alpha'}{2\pi} = \frac{2\theta - \alpha}{2\pi}$.

The function $\arctan\frac yx$ has the derivatives $-\frac y{x^2 + y^2}$ and $\frac x{x^2 + y^2}$. The second derivatives are $\frac{2xy}{(x^2 + y^2)^2}$ and $-\frac{2xy}{(x^2 + y^2)^2}$, so $\Delta$ gives $0$. The angle $\theta$ is a difference of two such functions, and so it is at rest, and so is the length of the shadow.

If $z$ comes near to a point of the hot arc, not an end, the shadow tends to the whole rim. If it comes near to a point of the cold arc, the shadow shrinks to nothing. So the border is right, with the exception of two points, and these do not count.
:::

If more arcs have temperatures of their own, one adds up the shadows. So for any continuous temperature $f$ on the rim one gets the state of rest like this: *look from $z$ through all points of the rim. For each point $w$ of the rim take the temperature at the other end of the line through $w$ and $z$. The mean of all these is the temperature at $z$.*

:::try rule
Test the rule in the middle, and close to the rim. Then make sure that it holds for every continuous $f$, and not only for steps.
+++ Ours
In the middle the other end is the opposite point, and the mean is that over the whole rim, as it must be. If $z$ is very close to a point $p$ of the rim, nearly every line through $z$ and a point $w$ that is not near $p$ hits the rim again near $p$. So nearly all temperatures in the mean are near $f(p)$. Therefore the rule fits the border.

A continuous $f$ can be approximated by steps, with an error of at most $\varepsilon$ everywhere on the rim. Then the means differ by at most $\varepsilon$ at each $z$. For steps each temperature is the mean over every circle around it that lies in the plate. So for $f$ this is true up to $2\varepsilon$, for every $\varepsilon > 0$, and therefore exactly.
:::

So the border decides everything, and the start decides nothing. How fast does the start lose its power?

:::try settle
Let the plate lie in a disc of radius $R$ around $0$, and let its border be kept at the temperatures that belong to the state of rest $h$. Let $A$ be the largest size of $u - h$ at the start. Show that at all times
$$|u - h| \le \frac A{\cos1}\,e^{-t/R^2} .$$
You may use: if $v_t = \Delta v$ and $v \le 0$ at the start and on the border at all times, then $v \le 0$ always.
+++ A hint
Find a number $k$ such that $w = e^{-kt}\cos\frac xR$ satisfies $w_t = \Delta w$. How small can the cosine be in the plate?
+++ Ours
$\Delta w = -\frac1{R^2}w$, so $k = \frac1{R^2}$. In the plate $\left|\frac xR\right| \le 1$, and the cosine is at least $\cos1$. So $\frac A{\cos1}w$ is at least $A$ at the start and positive on the border. Therefore $v = u - h - \frac A{\cos1}w$ is at most $0$ at the start and on the border, and so always. The same holds with $h - u$.
:::

An iron plate of $10$ by $10$ centimetres lies in a disc of radius $7.1$ centimetres. There $R^2 = 50$, and what is left of the start falls to $\frac1e$ in $50$ units, which are $3.6$ minutes. After an hour less than a millionth of it is left.

The rule that we used belongs to heat, and it is easy to see why it is true. Suppose $v \le 0$ at the start and on the border. For a small $\varepsilon > 0$ look at $v - \varepsilon t$. If it became positive somewhere, then at some time it would take its largest value, a positive one, at a point inside. There it is not falling, so $v_t \ge \varepsilon$. But at a largest value $v_{xx} \le 0$ and $v_{yy} \le 0$, so $v_t = \Delta v \le 0$. This is a contradiction, and so $v \le \varepsilon t$ for every $\varepsilon > 0$.

In the strict sense nothing is lost here either. The size of the difference of two plates has a convex logarithm, by the same calculation as for the rod. But at rest one looks at the border, and the past is a trace that becomes thinner without end.

# Two films
@ Can the past really disappear?

So far the past was always there. It came back, or it had left, or it had become too faint. Now we come to a law under which it is destroyed.

Here are two films. Each shows a quantity $u$ between $0$ and $1$ on a line, and in both of them every value moves to the right with a speed equal to itself. What has the value $1$ moves one unit in a second, and what has the value $\frac12$ moves half a unit.

:::piece films
:::

*Let the two films run.* The first begins with a jump at $\frac12$. In the second the value falls evenly from $1$ at $0$ to $0$ at $1$. From the first second on they show the same picture, for ever.

How can this be? The law only moves the values, and it changes none of them. So how can a difference disappear completely?

If larger values stand to your left, $u$ rises in front of you, the faster they come the faster. So the law is
$$u_t + u\,u_x = 0 .$$

:::try steep
Let $f$ be the start. As long as the solution is smooth, the value $f(y)$ is at the time $t$ at the place $y + t\,f(y)$. Check this, and find the slope of $u$ there. When does the solution stop being smooth?
+++ A hint
Walk with the speed $u$. How does $u$ change along your way?
+++ Ours
Along a way with $x' = u$ the value changes by $u_t + x'u_x = 0$. So it is constant, and then the speed is constant too. So $u(y + tf(y), t) = f(y)$. The derivative in $y$ gives $u_x \cdot (1 + tf'(y)) = f'(y)$, and
$$u_x = \frac{f'(y)}{1 + t\,f'(y)} .$$
Where $f$ falls, the slope becomes steeper and steeper, and at the time $-\frac1{f'(y)}$ it is infinite. The steepest place breaks first. In the second film the slope is $-1$ everywhere on the ramp, so the whole ramp breaks at once, at the time $1$.
:::

Before we go on, look at the places where $f$ *rises*. There the slope becomes flatter.

:::try fan
You see a wave of this kind, which has been smooth since its start. At some place it rises with the slope $\frac15$. How old is it?
+++ Ours
From $f' > 0$ follows $u_x = \frac{f'}{1 + tf'} < \frac1t$. So $t < 5$. As with the warm spot, we know a time before which it cannot have begun. The steepest rise that is possible at the age $t$ is $\frac1t$, and one comes as near to it as one likes with a very steep start.
:::

After the second $1$ the rule with the moving values is of no use, for some places would have to take several values at once. We need to know what is really kept. Say that $u$ is the density of something that is neither made nor lost. Then the amount between two places changes only by what flows in and out, and for our law the flow is $\frac{u^2}2$, because $\left(\frac{u^2}2\right)_x = u\,u_x$. This balance contains no slope, so it makes sense for jumps as well.

:::try jump
Let $u$ be $1$ to the left of a jump and $0$ to the right of it. How fast does the jump move? Show that both films agree after the second $1$.
+++ A hint
If the jump moves with the speed $s$, the amount grows by $s$ in a second. What flows in?
+++ Ours
On the left $\frac12$ flows in, and on the right nothing flows out. So $s = \frac12$. In the first film the jump is at $\frac12 + \frac t2$. In the second it is born at the time $1$ at the place $1$, and then it is at $1 + \frac{t - 1}2$. This is the same number.
:::

Where has the difference gone? From the left the value $1$ comes with the speed $1$ and runs into the jump, which has only the speed $\frac12$. On the right the jump runs into the value $0$. So everything runs into it, and nothing comes out. In the second film the jump has swallowed all values between $0$ and $1$ at a single moment.

*Here the past is not hidden. It is gone.* If someone shows you the picture at the time $1$, no thermometer and no mathematics can tell which film it was.

:::try energy
Multiply the law by $u$. For smooth solutions this gives a second balance, for the density $\frac{u^2}2$ with the flow $\frac{u^3}3$. How fast would the jump move if this balance decided? What happens to $\frac{u^2}2$ if the jump moves with the speed $\frac12$?
+++ Ours
In a second the region with $\frac{u^2}2 = \frac12$ grows by $s$, and $\frac13$ flows in. So $\frac s2 = \frac13$ and $s = \frac23$. The two balances contradict each other as soon as there is a jump, though for smooth solutions the one follows from the other. The equation does not tell which one is right. One must know which quantity is really kept.

If $u$ itself is kept, $s = \frac12$, and $\frac{u^2}2$ grows only by $\frac14$ in a second, while $\frac13$ flows in. The jump destroys $\frac1{12}$ in each second.
:::

We took it for granted that jumps like this are the right continuation. But the balance alone allows too much. Start with $0$ on the left and $1$ on the right.

:::try futures
Find two different futures for this start, both with the right balance. Which one do you believe?
+++ A hint
In one of them the jump stays a jump. In the other the values between $0$ and $1$ appear, and each moves with its own speed.
+++ Ours
A jump from $0$ to $1$ that moves with the speed $\frac12$ has the right balance: in a second the amount becomes smaller by $\frac12$, and $\frac12$ flows out.

The other future is $u = \frac xt$ for $0 \le x \le t$, with $0$ before and $1$ after it. It is continuous for $t > 0$, and between $0$ and $t$ we have $u_t + uu_x = -\frac x{t^2} + \frac xt \cdot \frac1t = 0$.

In the first future values come *out of* the jump on both sides, and nobody has put them there. The second one is the limit of the futures of steep smooth starts, which rise from $0$ to $1$ and never break. We believe the second.
:::

So with jumps the future is no longer determined by the law, and the past is no longer determined by the present. Something is missing in our description, and it must be something that happens inside of the jump.

# A little friction
@ What does it choose, and what does it leave?

A real jump has a width. Where the values change very quickly, neighbouring pieces rub against each other, and the difference is smoothed out as it is for heat. We add this to the law, with a small number $\varepsilon > 0$:
$$u_t + u\,u_x = \varepsilon\,u_{xx} .$$

:::try profile
Look for a wave that falls from $1$ on the far left to $0$ on the far right and runs with the speed $\frac12$ without change, $u = U\left(x - \frac t2\right)$. How much of $\frac{u^2}2$ does the friction destroy in a second? This is $\varepsilon\int u_x^2\,dx$.
+++ A hint
Integrate the equation for $U$ once. You get $\varepsilon U' = -\frac12U(1 - U)$.
+++ Ours
$-\frac12U' + UU' = \varepsilon U''$ gives $\varepsilon U' = \frac{U^2 - U}2$, and the constant is $0$ because of the values far out. The solution is $U(z) = \frac1{1 + e^{z/(2\varepsilon)}}$, up to a shift. Now
$$\varepsilon\int U'^2\,dz = \int\frac{U(1 - U)}2\,(-U')\,dz = \int_0^1\frac{U(1 - U)}2\,dU = \frac1{12} .$$
:::

The width of this wave is a few times $\varepsilon$. But the loss does not depend on $\varepsilon$ at all. *It is $\frac1{12}$ for much friction, for little friction, and for the jump, where no friction is left to be seen.*

What happens to a general start? In $1950$ and $1951$ Eberhard Hopf and Julian Cole published a substitution that turns this law into the law of heat.

:::try colehopf
Let $\varphi > 0$ satisfy $\varphi_t = \varepsilon\,\varphi_{xx}$. Show that $u = -2\varepsilon\,\frac{\varphi_x}\varphi$ satisfies the law with friction.
+++ A hint
Write $\varphi = e^{-\psi/(2\varepsilon)}$, so that $u = \psi_x$. Which equation does $\psi$ satisfy?
+++ Ours
$\varphi_t = -\frac{\psi_t}{2\varepsilon}\varphi$ and $\varphi_{xx} = \left(\frac{\psi_x^2}{4\varepsilon^2} - \frac{\psi_{xx}}{2\varepsilon}\right)\varphi$. So the heat equation says $-\psi_t = \frac{\psi_x^2}2 - \varepsilon\psi_{xx}$, or
$$\psi_t + \frac{\psi_x^2}2 = \varepsilon\,\psi_{xx} .$$
Take the derivative in $x$ and write $u$ for $\psi_x$. This is the law.
:::

So a wave with friction is a warm rod in disguise. Its start $f$ becomes the start $e^{-S(y)/(2\varepsilon)}$ with $S(y) = \int_0^yf$, this start spreads as a sum of bells, and one goes back to $u$. If one carries this out, one finds
that $u(x, t)$ is the mean of $\frac{x - y}t$ over all $y$ with the weights $e^{-H(y)/(2\varepsilon)}$, where
$$H(y) = \frac{(x - y)^2}{2t} + S(y) .$$

:::try weights
Check this formula. (The bell for $\varphi_t = \varepsilon\varphi_{xx}$ is $K_{\varepsilon t}$.) What happens when $\varepsilon$ becomes smaller and smaller?
+++ Ours
$\varphi(x, t)$ is a constant times $\int e^{-(x - y)^2/(4\varepsilon t)}\,e^{-S(y)/(2\varepsilon)}\,dy = \int e^{-H(y)/(2\varepsilon)}\,dy$. The derivative in $x$ brings the factor $-\frac{x - y}{2\varepsilon t}$ under the integral. Multiply by $-2\varepsilon$ and divide by $\varphi$, and the formula stands there.

If $\varepsilon$ is very small, all the weight sits where $H$ is as small as possible. If $H$ is smallest at only one $y$, then in the limit $u = \frac{x - y}t$ with this $y$.
:::

So a vanishing friction makes a choice, and we can calculate what it chooses. The value at $x$ comes from the place $y$ for which $\frac{(x - y)^2}{2t} + S(y)$ is smallest. For the start with $0$ on the left and $1$ on the right $S(y)$ is $0$ for $y \le 0$ and $y$ for $y \ge 0$. If $0 < x < t$, then $H$ falls up to $y = 0$, and after it $H$ has the slope $1 - \frac{x - y}t > 0$. So $y = 0$ and $u = \frac xt$. Friction chooses the continuous future, as we did.

And it tells what is left of the past.

:::law Only the total is left
Let the start $f$ be $1$ to the left of $0$ and $0$ to the right of $1$, let it fall in between in any way without rising, and let $M = \int_0^1f$. For every time $t \ge 2$ the vanishing friction leaves $u = 1$ to the left of $M + \frac t2$ and $u = 0$ to the right of it.
:::

:::try total
Prove it. For $y \le 0$ the smallest value of $H$ is $x - \frac t2$, and for $y \ge 1$ it is $M$, at least if $x - t \le 0$ and $x \ge 1$. Show that no $y$ between $0$ and $1$ does better than both.
+++ A hint
Since $f$ does not rise, $S$ is concave, so $S(y) \ge yM$ for $0 \le y \le 1$.
+++ Another hint
Look first at the place $x = M + \frac t2$, where the two values are the same. You need $\frac{(x - y)^2}{2t} + S(y) \ge M$.
+++ Ours
At $x = M + \frac t2$ let $p = M(1 - y)$. We need $\frac{(x - y)^2}{2t} \ge M - S(y)$, and $M - S(y) \le p$. With $q = M - y$ we have $x - y = \frac t2 + q$. Now
$$\frac1{2t}\left(\frac t2 + q\right)^2 = \frac t8 + \frac q2 + \frac{q^2}{2t},$$
and since $q^2 \le 1$ this does not fall with $t$ for $t \ge 2$. At $t = 2$ it is $\frac{(1 + q)^2}4 = \frac{(M + (1 - y))^2}4$. This is at least $M(1 - y) = p$, because the square of a mean is at least the product. So no $y$ between $0$ and $1$ does better there.

If $x$ moves to the left by some amount, $H(y)$ falls by $\frac{x - y}t$ times this amount, up to a term that is the same for all $y$. So it falls the more, the smaller $y$ is. So then the places $y \le 0$ win, with $y = x - t$ and $u = 1$. If $x$ moves to the right, the places $y \ge 1$ win, with $y = x$ and $u = 0$. (Here $x - t \le 0$ to the left of $M + \frac t2$, because $M \le 1 \le \frac t2$, and $x \ge 1$ to the right of it.)
:::

Infinitely many different ramps, steep ones, flat ones, bent ones, and after two seconds one number is left of them all.

But this holds in the limit without friction. What if a trace of friction remains?

:::piece rub
:::

*The two films once more, with friction.* The line below shows the greatest difference between them. Make the friction smaller and look what this does to the difference.

:::try still
Let the two films run with some friction $\varepsilon > 0$. Show that they never become the same.
+++ A hint
The two starts differ only between $0$ and $1$, and $S$ is the same outside. So the difference $d$ of the two functions $\varphi$ starts with $0$ outside of an interval, and it satisfies the law of heat. What did we learn of the size of such a difference?
+++ Another hint
If the two films agree at some time, the quotient of the two functions $\varphi$ is constant in $x$ at this time. What is it far out on the left?
+++ Ours
Suppose that the films agree at the time $T$. Then $\frac{\varphi_x}\varphi$ is the same for both, so $\varphi_1 = k\,\varphi_2$ with some number $k$. At the start both functions are at least $1$ to the left of $0$, so far out on the left they are not small at the time $T$, while their difference $d$ tends to $0$ there. Therefore $k = 1$, and $d = 0$ at the time $T$.

But $d$ is a temperature on an endless rod, and at the start it is $0$ outside of an interval. For the size $\int d^2$ the calculation of the convex logarithm works as before, because $d$ and its derivatives are so small far out that no boundary terms remain. So $d$ cannot become $0$, unless it was $0$ from the beginning. But the starts are different.
:::

*With friction, however little, the whole past is still there. Without it, it is gone.* This sounds like the wrong way round. But the less friction there is, the faster the difference between the films shrinks in the long run. With $\varepsilon = 0.02$ it is at the time $3$ about two parts in ten thousand, with $\varepsilon = 0.1$ still four in a thousand. In both cases it is there, and in both cases one would need a very good eye.

## Four problems

:::try eggs
**Two eggs.** An ostrich egg has about three times the length of a hen's egg. Suppose that it has the same shape and is made of the same stuff, and that both come from the same refrigerator into the same boiling water. How much longer does it take until the middle is just as warm? How does the time depend on the weight?
+++ Ours
Put the lens on it. With all lengths three times as large, all times are nine times as large, and the temperatures at corresponding points are the same. The weight is $27$ times as large. So the time grows like the weight to the power $\frac23$, since $27^{2/3} = 9$.
:::

:::try cellar
**A cool cellar.** The surface of the ground has the temperature $\cos\omega t$ in the course of the year, above and below its mean. Find a temperature $e^{-ax}\cos(\omega t - bx)$ in the depth $x$ that satisfies $u_t = \kappa\,u_{xx}$. In which depth is it warmest in winter? How much of the summer is left there? Take $\kappa = 0.5$ square millimetres per second for the ground.
+++ A hint
Take $e^{i\omega t - kx}$ with a complex number $k$, and look at the real part at the end.
+++ Ours
We need $i\omega = \kappa k^2$, so $k = (1 + i)\sqrt{\frac\omega{2\kappa}}$, with the sign for which the temperature stays bounded. So $a = b = \sqrt{\frac\omega{2\kappa}}$. In the depth $x = \frac\pi a$ the cosine is turned round, and it is warmest there when it is coldest above. There $e^{-\pi} = 4.3$ per cent of the difference between summer and mean are left.

A year has $3.16 \cdot 10^7$ seconds, so $\omega = 1.99 \cdot 10^{-7}$ per second, and $a = 0.45$ per metre. The depth is about $7$ metres. The daily change, which is $365$ times as fast, gets only to $\frac1{19}$ of this depth.
:::

:::try five
**A clap in five dimensions.** There the means over spheres satisfy $m_{tt} = m_{rr} + \frac4rm_r$, and no power of $r$ helps. Show that $w = r^2m_r + 3r\,m$ moves like a string. Does a clap end there?
+++ A hint
Calculate $w_{rr}$, and compare it with $r^2(m_{tt})_r + 3r\,m_{tt}$.
+++ Ours
We have $w_r = r^2m_{rr} + 5rm_r + 3m$ and $w_{rr} = r^2m_{rrr} + 7rm_{rr} + 8m_r$. On the other side $(m_{tt})_r = m_{rrr} + \frac4rm_{rr} - \frac4{r^2}m_r$, and so $w_{tt} = r^2m_{rrr} + 4rm_{rr} - 4m_r + 3rm_{rr} + 12m_r$. This is the same.

At $r = 0$ the string $w$ is held, and its slope there is $3m(0, t)$, three times what the listener hears. As in space, the slope at the wall is the push that has come from the distance $t$: $3m(0, t) = t^2\,\bar g\,'(t) + 3t\,\bar g(t)$. If $g$ is $0$ outside of a ball, the mean over the sphere of radius $t$ and its slope are $0$ as soon as the sphere has passed the ball. So a clap ends in five dimensions too.
:::

:::try trace
**The last trace.** Now let the ends of a rod of length $1$ be insulated, so that $u_x = 0$ there. The temperature is $u = b_0 + \sum_{n \ge 1}b_n\,e^{-n^2\pi^2t}\cos n\pi x$ with bounded numbers $b_n$. Let $b_1 \ne 0$. Where is the rod warmest after a long time?
+++ A hint
Look at $u_x$. You may use $|\sin n\varphi| \le n\,|\sin\varphi|$.
+++ Ours
We have $-u_x = \pi\sum n\,b_n\,e^{-n^2\pi^2t}\sin n\pi x$. For $0 < x < 1$ divide by $\pi\,e^{-\pi^2t}\sin\pi x$. The first term becomes $b_1$, and the others are together at most $\sum_{n \ge 2}n^2\,|b_n|\,e^{-(n^2 - 1)\pi^2t}$, which tends to $0$. So for all times after a certain one $u_x$ has the same sign on the whole rod. The warmest place is one of the *ends*, the left one for $b_1 > 0$. The last thing that an insulated rod remembers is on which side it was warmer.
:::

## Still open

**Where is the last trace?** Take a solid body in place of the rod, insulated everywhere. In the long run one shape is left of the differences in its warmth, as on the rod. In general it is the one that dies most slowly, and the warmest places draw near to the places where this shape is highest. There can be many, for instance a whole side of a square plate. In $1974$ Jeffrey Rauch asked whether they always lie on the surface. For some plates with holes it is not. For flat plates without holes and with a smooth rim a proof was announced in September $2026$, found by a computer system. Its formal version has been checked by computer, by others too. Preprints of the following months build on it and also allow rims with corners. In $2024$ Jaume de Dios Pont showed that there are convex bodies for which it is wrong, in spaces of very many dimensions. *But what about a convex body in our own space, a pebble?* We know of no proof and of no counterexample.

**In which worlds does a clap end?** In three dimensions, in five and in every larger odd number it does. In even dimensions it does not. But space may be curved, and it may be filled with something that acts on the sound. Jacques Hadamard asked for all equations of this kind for which a clap leaves silence behind. He thought that perhaps only the ordinary one has this property, up to simple changes. Later others were found. A complete list is still not known.

:::answer 3
**What can one still tell of the beginning?** Answer for the last time. Compare the string, the clap, the warm spot, the plate at rest and the two films. For each of them say what is still there, what can be read, and what is needed to read it.
:::

:::ours
**Our answer.** It depends on the law in between, and there are at least four ways to deal with a beginning.

A string between two walls gives everything back, and one well chosen place on it hears the whole story, if one has the patience. A clap in space is remembered, but elsewhere. It passes each listener once and leaves silence, and in the plane this silence never quite comes.

Heat keeps everything and hides it. On a rod two different beginnings never become equal, but what can be read after a while is the amount, the centre, and an age that cannot be exceeded. One can say something about the second half of the past, and next to nothing about the fine details of the first moment. If a border is held, even the amount and the centre fade, and what one sees is the border.

A wave that breaks destroys. Two films become one, and of a whole crowd of ramps only a single number is left. A trace of friction keeps the difference alive, and at the same time makes it vanishingly small.

So before one asks the present for the past, one has to know the law, and then one has to ask twice: is it still there, and can it be read?
:::

:::found
- That a plucked triangle does not shrink, and how to find the place of the pluck from one speed
- Why an irrational place on a string knows the whole beginning
- That the radius times the mean of a sound moves like a string, and so a clap ends in space
- The greatest possible age of a warm spot, and how the Earth's age was once misjudged
- That the logarithm of the size of a difference is convex, so that on a rod no difference is ever lost
- How to read the temperature in a round plate from the shadow of the hot arc
- How two waves become exactly the same, and the loss of $\frac1{12}$ that does not depend on the friction
- That after two seconds only the total is left of a falling ramp
:::
