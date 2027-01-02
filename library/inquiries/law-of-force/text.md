title: A handful of sparks
question: What does a law of force decide, and what does it leave to the beginning?
design: law-of-force
needs: velocity and acceleration, vectors, kinetic and potential energy, derivative and integral, ellipse, area under linear maps
colour: #3c3f8f
form: chapters

# A handful of sparks
@ What do all throws have in common?

A rocket bursts high above the town. Its sparks fly off in all directions, all equally fast. Each of them is then left to itself and falls, and each flies along its own curve. Those curves are of many kinds: some go up first, some sideways, some straight down.

*Look at all of them at one moment. What figure do they make?*

:::piece sparks
:::

*Let the time run.* We leave the air out of account, and the ground is far below.

:::try ball
What figure is it, and how does it move?
+++ A hint
Write down the place of one spark after the time $t$. It starts at the point $O$ with the velocity $ue$, where $e$ is an arrow of length $1$.
+++ Another hint
Which part of the formula is the same for all sparks?
+++ Ours
The place is $O + tu\,e + \frac12t^2g$, where $g$ is the arrow of gravity. The first and the last part are the same for all sparks. What is left is $tu\,e$, and for all directions $e$ these are the points at the distance $tu$ from the origin. So the sparks always lie on a *sphere*. Its radius grows evenly, $ut$, and its centre falls like a stone that somebody has let go at $O$.
:::

The curves are bent, each in its own way, and yet the sparks keep perfect order. Why? The law of force says how the *velocity* changes, and it says the same to all of them: in each second downwards by the same amount. It says nothing about the velocity itself. That was the gift of the rocket.

:::try apple
An apple hangs on a tree. Somebody aims a gun exactly at it. At the moment of the shot the apple falls. Does the bullet hit? Does it matter how fast the bullet is?
+++ A hint
What would happen without gravity?
+++ Another hint
How does the arrow from the bullet to the apple change?
+++ Ours
Without gravity the bullet would fly straight to the apple, which would have stayed where it was. Gravity moves both by the same $\frac12t^2g$ from the place where they would be without it. So the arrow from one to the other is the same as without gravity, and at some moment it is $0$. The bullet hits at every speed, if the ground does not come first.
:::

The *difference* of two throws knows nothing of gravity. It grows evenly, as in empty space. This is due to one property of the law. The force on a stone is the same wherever the stone is, so it drops out when two stones are compared.

Now look at the curves instead of the moments. Somebody stands at a window below the burst. Can a spark reach them?

:::try ceiling
Let $z$ be the height above $O$ and $r$ the distance from the vertical line through $O$. Which points $(r, z)$ are reached by some spark at some time?
+++ A hint
A point is reached at the time $t$ if it lies on the sphere at this time. Write this as an equation for $\tau = t^2$.
+++ Another hint
$r^2 + \left(z + \frac12g\tau\right)^2 = u^2\tau$. When has this a solution $\tau \ge 0$?
+++ Ours
Here $g$ is the size of the acceleration. Sorted by powers of $\tau$ the equation is
$$\tfrac{g^2}4\tau^2 - (u^2 - gz)\,\tau + r^2 + z^2 = 0 .$$
For real solutions we need $(u^2 - gz)^2 \ge g^2(r^2 + z^2)$, that is $u^4 - 2u^2gz \ge g^2r^2$, or
$$z \le \frac{u^2}{2g} - \frac{g\,r^2}{2u^2} .$$
Then $gz < u^2$, so the sum of the solutions is positive. Their product is not negative, so there is a solution $\tau \ge 0$. The condition is also enough.
:::

So there is a ceiling, and nobody outside it need fear a spark. It is a parabola that hangs over the burst like a bell. Put $H = \frac{u^2}{2g}$, the height to which the highest spark rises. Then the ceiling is $z = H - \frac{r^2}{4H}$, and the focus of this parabola is the point $O$ where the rocket burst.

:::law The bell
Sparks start from one point at the same speed $u$ in all directions and fall with the acceleration $g$. With $H = \frac{u^2}{2g}$ they reach exactly the points with $z \le H - \frac{r^2}{4H}$.
:::

:::answer 0
A first answer, however rough. **What does a law of force decide, and what does it leave to the beginning?** For the sparks: what did gravity settle, and what did the rocket settle?
:::

# Everybody is on time
@ What if the force grows with the distance?

Now another law. Let the sparks be tied to a centre by rubber threads, so that each is pulled towards the centre in proportion to its distance:
$$x'' = -\omega^2x .$$
Let the rocket burst at the point $p$, not at the centre. Here the force is different at each place. Does any order remain?

:::try gather
Find the places of the sparks at the time $t$. What figure do they make? What happens at the time $\frac\pi\omega$?
+++ A hint
$p\cos\omega t$ obeys the law. So does $\frac{ue}\omega\sin\omega t$. What about the sum? Where does it start, and how fast?
+++ Ours
The law has only the place itself in it, and no products. So the sum of two motions that obey it obeys it, too. The spark with the initial velocity $ue$ is at
$$x(t) = p\cos\omega t + \frac{\sin\omega t}\omega\,ue .$$
Again this is a sphere, with the centre $p\cos\omega t$ and the radius $\frac u\omega|\sin\omega t|$. The sphere grows, and then it *shrinks*. At the time $\frac\pi\omega$ its radius is $0$, and all the sparks are together again, at the point $-p$ opposite the burst. They fly through one another, and at the time $\frac{2\pi}\omega$ they meet where they began.
:::

:::piece gather
:::

*Choose the law, and let the time run.* The sparks take quite different ways, long ones and short ones. Yet they are all back together. The long ways are travelled faster, by exactly the right amount.

:::try shape
What do the ways look like? Show that each spark runs on an ellipse around the centre, or to and fro on a line.
+++ A hint
In the plane spanned by $p$ and $q = \frac{ue}\omega$, what is $p\cos\varphi + q\sin\varphi$?
+++ Ours
The circle of all $(\cos\varphi, \sin\varphi)$ is carried by the linear map that sends $(1,0)$ to $p$ and $(0,1)$ to $q$. If $p$ and $q$ are not parallel, this map squeezes the circle into an ellipse with the centre $0$. If they are parallel, it is squeezed flat, and the spark goes to and fro. The time enters only through $\varphi = \omega t$. So every way takes the time $\frac{2\pi}\omega$, whatever its size and shape.
:::

What does such a law do with a whole *crowd* of beginnings, with different places and different velocities? It carries each start $(p, w)$ to $p\cos\omega t + \frac{\sin\omega t}\omega w$. At the time $\frac\pi\omega$ this is $-p$, whatever $w$ is. If one takes a photograph of a crowd of bodies on rubber threads and another one half a period later, then the second is the first, turned by $180^\circ$ about the centre, and nothing in the two pictures tells how fast anybody was.

:::try away
Turn the sign round: $x'' = \omega^2x$, and let $p \ne 0$. Everything is pushed *away* from the centre, in proportion to the distance. A rocket bursts at $p$. Do the sparks still lie on a sphere? Is there one that comes to rest?
+++ A hint
Which functions are their own second derivative? Use $C(t) = \frac{e^{\omega t} + e^{-\omega t}}2$ and $S(t) = \frac{e^{\omega t} - e^{-\omega t}}2$.
+++ Ours
$x(t) = p\,C(t) + \frac{ue}\omega S(t)$ has the right beginning, and it obeys the law. So they lie on a sphere with the centre $p\,C(t)$ and the radius $\frac u\omega S(t)$, and it only grows.

Written with $e^{\omega t}$ and $e^{-\omega t}$ the place is $\frac12\left(p + \frac{ue}\omega\right)e^{\omega t} + \frac12\left(p - \frac{ue}\omega\right)e^{-\omega t}$. If $ue = -\omega p$, the first part is missing, and the spark creeps towards the centre for ever. That needs the right direction and exactly the right speed $u = \omega|p|$. All others are thrown out in the end.
:::

So far the law was so simple that one could follow all sparks at once. They kept to a sphere because the force was constant or in proportion to the place. What does the sky do?

# The Moon falls
@ Do sparks come back from the sky?

The Moon goes round the Earth at the distance of $384\,000$ kilometres, once in $27.3$ days. If nothing pulled it, it would fly off along a straight line. So it does fall: from this line, towards us.

:::try moon
How far does the Moon fall in one second? An apple falls $4.9$ metres in the first second. Compare. The Moon is $60$ times as far from the centre of the Earth as the apple.
+++ A hint
On a circle of radius $r$ with the period $T$ the acceleration is $\frac{4\pi^2r}{T^2}$.
+++ Ours
$27.3$ days are $2.36$ million seconds. So the acceleration is $\frac{4\pi^2\cdot3.84\cdot10^8}{(2.36\cdot10^6)^2} = 0.00272$ metres per second squared. In one second the Moon falls half of this, $1.36$ *millimetres*. The apple falls $4.9$ metres, and that is $3600$ times as much. And $3600 = 60^2$.

Put differently: the Moon falls in one *minute* as far as the apple in one *second*.
:::

So we take this law: a body at the place $x$, seen from the centre, has the acceleration $\frac\mu{r^2}$ towards it, where $r = |x|$ and $\mu$ is a constant. It is no longer simple. The sum of two motions does not obey it. We can't write down the place at the time $t$ with the usual functions. But one thing in this law is as simple as can be, if one looks at the velocity instead of the place.

:::try wheel
The pull points to the centre, so it does not change the product $\ell$ of the distance $r$ and the part of the velocity across the line to the centre. This means $r^2\theta' = \ell$ with a constant $\ell$, where $\theta$ is the direction in which one sees the body from the centre. Let $\ell$ be different from $0$. Show that the velocity changes by equal amounts for equal *angles*. On what curve does the tip of the arrow of velocity move?
+++ A hint
The velocity changes at the rate $\frac\mu{r^2}$ per second. By how much does it change for each unit of angle?
+++ Ours
For each unit of angle the change is $\frac{\mu/r^2}{\theta'} = \frac{\mu/r^2}{\ell/r^2} = \frac\mu\ell$. The distance has dropped out. So while the direction to the body turns evenly through the angles, the velocity changes by steps of always the same length, and the direction of the steps turns evenly, too, since it points to the centre. A curve with steps of equal length, each turned by the same angle against the one before, is a *circle*, with the radius $\frac\mu\ell$.
:::

The arrow of velocity runs on a circle, and not about its middle in general. The library has [this circle and what follows from it](A:geo.mechanics.velocity-circle): if the energy $E = \frac12|v|^2 - \frac\mu r$ is negative and $\ell \ne 0$, the body moves on an ellipse with the centre of force in one focus. Two more things can be known, [and they are in Kepler's laws](A:ana.ode.kepler). The long axis of the ellipse has the length $2a$ with $a = \frac\mu{2|E|}$, and the period is $T = 2\pi\sqrt{\frac{a^3}\mu}$.

Look at what is missing there. The axis and the period depend on the *energy alone*. They don't depend on the direction in which the body was thrown.

:::try return
A satellite in the sky breaks apart. The pieces fly in all directions, all with the same speed $u$, seen from the centre of force. Let $u$ be so small that the energy is negative. What happens to the pieces? (Forget those that run into the Earth.)
+++ A hint
They all start at the same distance $r$ and with the same speed. What does this say about $E$?
+++ Ours
They all have the same energy $\frac12u^2 - \frac\mu r$. So their ellipses, thin ones and round ones, all have axes of the same length, and *all pieces have the same period*. Each comes back to the place of the break after the time $T$, as its ellipse is closed. So they all meet there again, at the same moment.
:::

The sparks come back from the sky as they came back from the rubber threads, though not by way of the opposite point, and not on spheres. In between they are scattered over a whole region.

:::piece sky
:::

*Let the time run. What is the shape of the region?*

:::try bell
Let $S$ be the centre of force and $P$ the place of the break. Show that a piece never gets further out than to points $X$ with
$$|XS| + |XP| = 4a - |SP| .$$
Which figure do these points form?
+++ A hint
On an ellipse with the foci $S$ and $F$ each point has the same sum of distances to $S$ and $F$, namely $2a$. This holds for $P$, too.
+++ Another hint
The second focus $F$ is different for each piece. But how far is it from $P$?
+++ Ours
$P$ lies on the ellipse, so $|PF| = 2a - |SP|$. If the piece comes to $X$, then also $|XF| = 2a - |XS|$. And $|XP| \le |XF| + |FP|$. Together
$$|XP| \le 4a - |XS| - |SP| .$$
So all pieces stay within the curve on which $|XS| + |XP|$ has the value $4a - |SP|$. This is again an *ellipse*, with the foci $S$ and $P$.
:::

Every point inside this ellipse, apart from $S$ itself, is reached, too. For such a point $X$ one needs a focus $F$ at the distance $2a - |SP|$ from $P$ and at the distance $2a - |XS|$ from $X$. Two circles have a common point if the distance of their centres is not more than the sum of the radii, and not less than their difference, and both hold here. So the ellipse is for the sky what the bell was for the rocket. Let the centre of force go very far down, and its focus disappears to infinity. The ellipse opens and becomes a parabola with the focus $P$. It is the bell over the town.

:::law Sparks under gravity
Let bodies start from $P$ in all directions with the same speed, attracted to $S$ with the acceleration $\frac\mu{r^2}$, and let their common energy be $E < 0$. Put $a = \frac\mu{2|E|}$. Those that do not run into $S$ are all back at $P$ after the time $2\pi\sqrt{\frac{a^3}\mu}$. Each of them stays within the ellipse $|XS| + |XP| = 4a - |SP|$.
:::

Between the threads and the sky there is a bridge, and it goes through the Earth.

:::try tunnel
Suppose that somebody has drilled straight tunnels from town to town, and that a carriage slides in them without friction or air. Suppose also that the pull inside the Earth points to the centre and falls off evenly, from $g = 9.8$ at the surface to $0$ in the centre. That would be so if the Earth were equally dense everywhere. How long does a ride take, with no engine, over $300$ kilometres? To the other side of the world?
+++ A hint
Let $s$ be the place in the tunnel, counted from its middle. Which part of the pull acts along the tunnel?
+++ Another hint
The pull at the distance $r$ from the centre is $\frac gRr$, with the radius $R = 6370$ kilometres. Its part along the tunnel is $\frac gRr\cdot\frac sr$.
+++ Ours
Along the tunnel the acceleration is $-\frac gRs$. This is the law of the rubber threads, with $\omega^2 = \frac gR$, in *every* tunnel. So each ride takes half a period, $\pi\sqrt{\frac Rg} = 2533$ seconds. That is $42$ minutes, to the next town and to the other side of the world.

A satellite that skims the ground on a circle needs the acceleration $\omega^2R = g$, so it has the same $\omega$. So if a tunnel goes right through the centre and a carriage is let go when the satellite passes over, both arrive on the other side at the same moment.
:::

Two laws have now brought all sparks home, the one in which the force grows like the distance, and the one in which it falls like its square. Joseph Bertrand proved in 1873 that [these two are alone](https://en.wikipedia.org/wiki/Bertrand%27s_theorem) in one respect. Among all pulls towards a centre that depend on the distance only, they are the only ones for which every orbit that stays within bounds, without running into the centre, closes.

:::answer 1
**What does a law of force decide, and what does it leave to the beginning?** The sparks began differently and met again. What had they in common from the beginning, and what did the law make of it?
:::

# A valley from its periods
@ Can one read the law from the motions?

We have gone from the law to the motion. Now let us go back. A ball rolls without friction in a valley, or a bead slides on a level wire in a field of force, and we can't see the valley. All we are told is how long it takes to go to and fro, for each energy. What do we know about the valley?

Let the motion be on a line, with the mass $1$ and the potential energy $U(x)$, which has its lowest value $0$ at $x = 0$ and rises on both sides. At the energy $h$ the body swings between the two places where $U = h$.

The easiest valley is $U = \frac12x^2$. There every swing takes the time $2\pi$, as with the rubber threads. Is it the only one in which all swings take equally long?

:::try twosprings
Find another one. Let the valley be $\frac12\alpha^2x^2$ on the right and $\frac12\beta^2x^2$ on the left. How long does a swing take?
+++ A hint
On each side the body makes half a swing of a known kind.
+++ Ours
On the right it goes out and back in the time $\frac\pi\alpha$, whatever the energy, and on the left in $\frac\pi\beta$. In all the swing takes $\frac\pi\alpha + \frac\pi\beta$, for each energy. With $\frac1\alpha + \frac1\beta = 2$ this is $2\pi$. So there are many valleys that keep the same time, steep on one side and flat on the other.
:::

This valley has a flaw at the bottom, where its curvature jumps. Is that the price? Let us tilt a parabola instead. We push each of its points to the side, by an amount that grows with the height.

:::piece valley
:::

*Tilt the valley, and start both balls at the same height.* One is in the upright parabola and one in the tilted one. What do you notice when they come back?

:::try tilted
Describe the tilted valley by $x = s + \frac k2s^2$, $U = \frac12s^2$, with $k \ge 0$ and $k|s| < 1$. So the point at the height $\frac12s^2$ has been moved by $\frac k2s^2$. Show that every swing in it takes the time $2\pi$.
+++ A hint
If the energy is $\frac12A^2$, put $s = A\sin\varphi$. What is the velocity? What is $x'$ in terms of $\varphi'$?
+++ Another hint
$\frac12x'^2 = \frac12A^2 - \frac12s^2$, so $x' = A\cos\varphi$. And $x' = (1 + ks)\,s'$.
+++ Ours
We have $s' = A\cos\varphi\cdot\varphi'$. So $A\cos\varphi = (1 + ks)\,A\cos\varphi\cdot\varphi'$, and
$$(1 + kA\sin\varphi)\,\varphi' = 1 .$$
For one swing $\varphi$ runs from $0$ to $2\pi$. The time it takes is
$$\int_0^{2\pi}(1 + kA\sin\varphi)\,d\varphi = 2\pi .$$
On the right the body loses time, since the way is longer there. On the left it wins back exactly as much, *at each height*.
:::

Now we can guess what the time depends on. At each height the tilting has moved the right wall and the left wall by the same amount in the same direction. What has it left alone? The *width* of the valley at each height.

:::try widths
Let $W(h)$ be the width of the valley at the height $h$, that is the distance of the two places with $U = h$. Show that the time of a swing with the energy $E$ is
$$T(E) = \sqrt2\int_0^E\frac{W'(h)}{\sqrt{E - h}}\,dh .$$
+++ A hint
How long is the body between the heights $h$ and $h + dh$ during one swing? It passes them four times.
+++ Ours
At the height $h$ the speed is $\sqrt{2(E - h)}$. Between $h$ and $h + dh$ the two walls together have the horizontal length $W'(h)\,dh$. Each part is passed twice, outwards and back. So the time spent there is $\frac{2W'(h)\,dh}{\sqrt{2(E-h)}}$. Adding up gives the formula.
:::

So two valleys with equal widths at all heights have equal times at all energies. And the reverse?

:::try unroll
Show that the times decide the widths:
$$W(H) = \frac1{\sqrt2\,\pi}\int_0^H\frac{T(E)}{\sqrt{H - E}}\,dE .$$
+++ A hint
Put the formula for $T$ into the right side and exchange the order of the two integrals.
+++ Another hint
For $h < H$ the integral $\int_h^H\frac{dE}{\sqrt{(H-E)(E-h)}}$ does not depend on $h$ and $H$. Put $E = h + (H-h)\sin^2\varphi$.
+++ Ours
After the exchange the right side is
$$\frac1\pi\int_0^HW'(h)\,I(h)\,dh ,$$
$$I(h) = \int_h^H\frac{dE}{\sqrt{(H-E)(E-h)}} .$$
With $E = h + (H-h)\sin^2\varphi$ one has $dE = 2(H-h)\sin\varphi\cos\varphi\,d\varphi$, and the root is $(H-h)\sin\varphi\cos\varphi$. So the inner integral is $\int_0^{\pi/2}2\,d\varphi = \pi$. What remains is $\int_0^HW'(h)\,dh = W(H)$. All functions in it are positive, so the order of the integrals may be exchanged.
:::

:::law What the periods know
Two valleys have the same time of swing for every energy if and only if they are equally wide at every height.
:::

The trick with the second integral is due to Niels Henrik Abel. It answers our question to the letter. The motions tell the widths and nothing else. If one knows in addition that the valley is symmetric, one knows it all. If not, there remains a whole world of valleys that no clock can tell apart.

# A force that does no work
@ What if the force depends on the velocity?

All forces so far asked a body *where* it is. There is another kind. A charged particle in a magnetic field is pushed sideways, at a right angle to its velocity, and the more, the faster it is. If the field points upwards and the motion is level, the law is
$$v' = \omega Jv .$$
Here $J$ turns an arrow by $90^\circ$ to the left, and the number $\omega$ comes from the charge, the mass and the strength of the field. We choose the signs so that $\omega > 0$.

:::try nowork
What happens to the speed? On what curve does the particle run, and how long does one round take?
+++ A hint
How does $|v|^2 = v\cdot v$ change?
+++ Ours
The rate of $|v|^2$ is $2v\cdot v' = 2\omega\,v\cdot Jv = 0$. So the speed stays the same. Only the direction of $v$ changes, and it turns at the constant rate $\omega$. A curve that is run through at a constant speed while its direction turns evenly is a circle. In the time $\frac{2\pi}\omega$ the direction has turned once. So each round takes this time. The length of the round is $\frac{2\pi}\omega|v|$, so the radius is $\frac{|v|}\omega$.
:::

Fast particles make large circles and slow ones small circles, and all need the same time. This is once more a law that keeps time. What does it do with a handful of sparks?

:::try circles
Charged sparks start from a point $P$, in all directions of the level plane and with *different* speeds. Where are they at the time $t$? When do they meet?
+++ A hint
The velocity at the time $t$ is the initial velocity turned by $\omega t$. Where does one get by adding up?
+++ Another hint
In how large an arc has a particle run at the time $t$? How long is the chord?
+++ Ours
At the time $t$ a particle with the speed $u$ has run through the angle $\omega t$ on a circle of radius $\frac u\omega$. The chord from $P$ to its place has the length $\frac{2u}\omega\left|\sin\frac{\omega t}2\right|$. Sparks with equal speed therefore lie on a circle about $P$. It grows until the time $\frac\pi\omega$, and then it shrinks. At the time $\frac{2\pi}\omega$ *all* are back at $P$, the fast ones and the slow ones.
:::

Now let another force act in addition, a constant one that pulls to the east, say. Does the particle drift to the east?

:::try drift
Let $v' = \omega Jv + f$ with a fixed arrow $f$. Find an observer, moving at a constant velocity $d$, for whom the force $f$ is not there. How does the particle move?
+++ A hint
Put $v = d + w$, where $w$ is the velocity seen by the observer. Choose $d$ so that $f$ drops out.
+++ Ours
As $d$ is constant, $w' = v' = \omega Jd + \omega Jw + f$. We want $\omega Jd = -f$. Turning by $90^\circ$ twice is the same as the minus sign, so $d = \frac1\omega Jf$ does it: $\omega J\frac1\omega Jf = -f$. For this observer $w' = \omega Jw$, and the particle runs in circles.

So we see circles whose centre moves with the velocity $\frac1\omega Jf$. This is at a *right angle* to the force. Who pulls to the east drives the particle to the north. The drift does not depend on how the particle began. It has the size $\frac{|f|}\omega$.
:::

:::piece drift
:::

*Choose the beginning.* From rest the particle first follows the force, but as soon as it moves, the field bends its way. It comes to rest again, a little further *to the side*. It has not followed the pull at all in the end.

:::try sideways
Let the particle start at rest. How far does it get in the direction of the force at the most? How far to the side in one round?
+++ A hint
Which velocity does the moving observer see at the beginning? How large are the circles for this observer?
+++ Ours
At the start $v = 0$, so $w = -d$, with the size $\frac{|f|}\omega$. The circles have the radius $\varrho = \frac{|f|}{\omega^2}$. The particle starts at a point of the circle where the movement of the circle and that on the circle cancel. So its way is that of a point on the rim of a rolling wheel. In the direction of the force it gets as far as the diameter, $\frac{2|f|}{\omega^2}$, and then back again. To the side it gets by $\frac{2\pi}\omega\cdot\frac{|f|}\omega = 2\pi\varrho$ in each round.
:::

A law of force can thus do something quite different from what the word "force" suggests. It says only how the velocity changes. What becomes of it depends on what the changed velocity does to the force.

:::answer 2
**What does a law of force decide, and what does it leave to the beginning?** You have now seen laws under which all beginnings share something: a sphere, a period, a drift. Can you say what is shared under *every* law?
:::

# A cloud of beginnings
@ What can no law do with a handful?

So far we looked for laws that treat a handful kindly. Now let the law be any. Is there something that it can't help doing?

Let a body move on a line. Its state at a moment is its place $x$ and its velocity $v$, so it is a point in a plane. We don't know the beginning exactly. Let us say that it lies somewhere in a small patch of this plane. What becomes of the patch?

:::try shear
First no force at all. Each point $(x, v)$ goes to $(x + tv, v)$. What happens to a square patch? What happens to its area? And what does a constant force change?
+++ A hint
Each horizontal line is pushed along itself.
+++ Ours
The upper lines are pushed further than the lower ones, each as a whole. The square becomes a parallelogram that leans over more and more. Its area stays the same, since at each height its width is what it was. A constant force $g$ takes $(x, v)$ to $\left(x + tv + \frac12gt^2, v + gt\right)$. This is the same push and then a shift of the whole plane, and a shift does not change areas.
:::

:::piece cloud
:::

*Choose a force and let the time run.* The patch is stretched, bent, rolled up. The picture also gives its area.

:::try kick
Let the force be *any* function $F(x)$ of the place, acting in short kicks: after each time $\tau$ the velocity jumps from $v$ to $v + \tau F(x)$, and between the kicks the body flies freely. What happens to the area of a patch?
+++ A hint
In the plane of $(x, v)$, in which direction does a kick move a point? By how much?
+++ Ours
A kick moves each point *vertically*, and all points on a vertical line by the same amount. So it pushes each vertical line along itself. Above each place $x$ the patch is as high as it was before, and so its area is the same. The free flight pushes the horizontal lines along themselves and does not change the area either. So the area stays the same for ever, whatever $F$ is, and even if $F$ is another function at each kick.
:::

If the kicks come faster and faster and become weaker in proportion, the motion with a steady force arises. For this, too, [the area stays the same](A:geo.mechanics.flow). The theorem bears the name of Joseph Liouville. It holds for many bodies in space as well, with the volume in the space of all places and momenta.

:::law The patch keeps its area
Let a body move on a line under kicks that depend on the place and on the number of the kick, and fly freely in between. Then any patch of beginnings in the plane of place and velocity has the same area at all times.
:::

This is what every law of this kind has to respect. What does it cost to bring bodies together?

:::try squeeze
A crowd of bodies on a line fills a square patch. Their places lie within one metre, and their velocities within one metre a second. Forces that depend on place and time shall bring them so close together that all places lie within one centimetre. What can be said of their velocities at this moment?
+++ A hint
The patch now lies in a strip that is $0.01$ wide. Which height must it have at the least?
+++ Ours
The area is still $1$. Above each place the patch has a certain height, and the heights, added up over a width of $0.01$, must give $1$. So there is a place above which the velocities fill a length of at least $100$ metres a second. Who wants all in one place has to put up with very different speeds. So the crowd does not stay there. It flies apart at once.
:::

The sparks on rubber threads paid this price. After half a period they were all in one place, and their velocities were as different as at the burst. A lens that gathers light in a point makes the rays meet there under large angles, for the same reason.

:::try friction
Let there be friction as well: $v' = F(x) - cv$. What happens to the area now?
+++ A hint
What does a kick $v \mapsto v + \tau F(x) - \tau cv$ do with the vertical lines?
+++ Ours
It shrinks each vertical line by the factor $1 - \tau c$ and then pushes it along itself. So each kick multiplies the area by $1 - \tau c$. After the time $t$ there have been $\frac t\tau$ kicks, and for small $\tau$ the product is nearly $e^{-ct}$. With friction the area dies out like $e^{-ct}$, *at the same rate in every valley*. That is how all beginnings can end at one point of rest: their patch has shrunk to nothing.
:::

Without friction nothing can be swallowed. This has a strange consequence for motions that stay in a bounded region.

:::try back
A motion without friction, under a force that depends on the place alone, takes place in a region of the plane with the finite area $A$. Choose a patch with a positive area $a$, as small as you like. Show that some bodies that begin in the patch are in it again later, after a whole number of minutes.
+++ A hint
Look at the patch after $0, 1, 2, 3, \dots$ minutes. How many of these can lie side by side?
+++ Another hint
If the patch after $i$ minutes and the patch after $j$ minutes overlap, look back $i$ minutes earlier.
+++ Ours
All these patches have the area $a$ and lie in a region with the area $A$. If $n > \frac Aa$, the first $n$ can't all be disjoint. So there are $i < j$ for which the patches after $i$ and after $j$ minutes have a common state. One body of the patch is in this state after $j$ minutes, and one after $i$ minutes. As a state has only one past, we may turn back the clock by $i$ minutes. So there is a state that is in the patch at the start and is also reached from the patch after $j - i$ minutes.
:::

Henri Poincaré saw this in his work on the planets. Where no friction eats up the area and nothing escapes, no patch is ever left for good by all that began in it.

# What no law can do
@ Where does the deciding end?

A law of force together with a beginning decides the motion. We have relied on this all the time. It is [a theorem](A:ana.contract.picard) about forces that are smooth enough, and it is not true of all.

:::try dome
Let the force on a line be $F(x) = \sqrt{|x|}$, pushing to the right. A body of mass $1$ lies at $x = 0$ at rest. What happens?
+++ A hint
It can stay there. Try also $x = ct^4$.
+++ Ours
$x = 0$ for all times obeys the law, for $F(0) = 0$. But so does $x = \frac{t^4}{144}$: its second derivative is $\frac{12t^2}{144} = \frac{t^2}{12}$, and this is $\sqrt x$. It also starts from rest at $0$. And one can wait: $x = 0$ until any moment $s$ and then $\frac{(t-s)^4}{144}$. So the body may stay where it is for a year and then set off, *with no cause in the law*.
:::

John Norton has described [a dome](https://en.wikipedia.org/wiki/Norton%27s_dome) of this kind, with a ball on top, and philosophers have discussed it since. In the mathematics there is no riddle. The force is infinitely steep at $0$, and the theorem does not speak of such forces.

The second end is a wish that no beginning fulfils. Fix some charges in space. Is there a place in the empty space between them where another charge could rest in a hollow of the energy, so that every small push has to lift it?

:::try hollow
In a hollow the potential energy would be smaller than everywhere around it. The energy is a sum of terms $\pm\frac{q}{|x - b|}$, one for each fixed charge at a place $b$. Show that there is no such place.
+++ A hint
What is the mean of $\frac1{|x - b|}$ over a small sphere that does not enclose $b$?
+++ Another hint
The function $\frac1{|x-b|}$ satisfies $f_{xx} + f_{yy} + f_{zz} = 0$ away from $b$.
+++ Ours
For functions with $f_{xx} + f_{yy} + f_{zz} = 0$ [the mean over each sphere is the value in its centre](A:ana.pde.mean-value), as long as the ball lies where the function is defined. This holds for each term, and so for the sum $U$. If $U$ were smaller at the point $x$ than everywhere else on a small sphere around $x$, the mean would be larger than $U(x)$. That contradicts the theorem.
:::

Samuel Earnshaw proved this [in 1839](https://en.wikipedia.org/wiki/Earnshaw%27s_theorem). A charge in empty space never lies in a hollow of the energy. If one wants to hold it fast, one needs something else: friction, forces that change in time, or a magnetic field, which bends the way of the charge into circles.

And what about more than two bodies in the sky, each attracting all others? Already for three nobody has a simple formula, and some of the motions are very wild. But there are also islands of order.

:::try triangle
Three bodies with *any* masses $m_1, m_2, m_3$ stand in the corners of a triangle with equal sides $d$. Each attracts the others according to the law of gravity. In which direction is each of them pulled? How can they move so that the triangle only turns?
+++ A hint
The acceleration of the first one is $\frac{G m_2}{d^3}(x_2 - x_1) + \frac{Gm_3}{d^3}(x_3 - x_1)$.
+++ Another hint
Let $c$ be the centre of mass, so $m_1x_1 + m_2x_2 + m_3x_3 = Mc$ with $M = m_1 + m_2 + m_3$.
+++ Ours
We may add the term $\frac{Gm_1}{d^3}(x_1 - x_1) = 0$. Then the acceleration of the first body is
$$\frac G{d^3}\bigl(m_1x_1 + m_2x_2 + m_3x_3 - Mx_1\bigr) = \frac{GM}{d^3}(c - x_1) ,$$
and for the others it is the same with their places. So each one is pulled towards the centre of mass, and *in proportion to its distance from it*, with the same factor. As long as the sides are equal to $d$, gravity looks like the law of the rubber threads. So if the whole triangle turns about $c$ at the rate $\omega$ with $\omega^2 = \frac{GM}{d^3}$, then each body has exactly the acceleration that the circle requires, whatever the masses are.
:::

Joseph-Louis Lagrange found this triangle. It can be seen in the sky. Two swarms of small planets, the Trojans, run on the orbit of Jupiter, sixty degrees before it and sixty degrees behind, near the third corners of the two triangles with the Sun and Jupiter.

With more bodies even the time for which the law decides can come to an end. Zhihong Xia showed in his doctoral thesis of 1988 that five bodies can be started in such a way that they are [thrown out to infinity in a finite time](https://en.wikipedia.org/wiki/Painlev%C3%A9_conjecture), without any two of them having collided. Jinxin Xue [did the same with four](https://arxiv.org/abs/1409.0048). Afterwards the law says nothing, since some of the bodies are no longer anywhere.

# Your turn
@ What do all beginnings share?

Four problems. Do not follow a single body. Look at all beginnings at once.

:::try wires
**The quickest chute.** From a point $A$ straight wires lead down in all directions. On each there is a bead. At the same moment all beads are released from rest, and they slide without friction. Where are they after the time $t$? Use this to find the straight chute that leads from $A$ to a slanting roof below in the *shortest time*.
+++ A hint
On a wire that makes the angle $\alpha$ with the vertical the acceleration is $g\cos\alpha$.
+++ Another hint
In a circle with the vertical diameter $D$ and the highest point $A$, how long is the chord from $A$ that makes the angle $\alpha$ with the diameter?
+++ Ours
After the time $t$ the bead has come $\frac12gt^2\cos\alpha$ along the wire. That is the chord of a circle with the vertical diameter $D = \frac12gt^2$ below $A$. So all beads are on a *sphere* that hangs from $A$ and grows.

The quickest chute leads to the point $B$ where this sphere first touches the roof. At the touching point the radius $CB$ is perpendicular to the roof, and $CA$ is vertical. The triangle $ABC$ has two equal sides $CA$ and $CB$. So the chute $AB$ halves the angle between the vertical and the perpendicular to the roof. Galileo Galilei already knew that the chords of a circle from its highest point are all run through in the same time.
:::

:::try tool
**The lost spanner.** An astronaut floats beside the station, $7700$ metres a second fast on a circle around the Earth that takes $5560$ seconds. She throws a spanner *forwards*, at one metre a second. Where is it, seen from the station, after one round of the station?
+++ A hint
The spanner comes back to the place where it was thrown. When?
+++ Another hint
Throwing forwards makes the energy larger. What does this do to $a = \frac\mu{2|E|}$, and to the period $2\pi\sqrt{a^3/\mu}$? For a small change $\delta v$ of the speed on a circle, $a$ grows by the share $2\frac{\delta v}v$.
+++ Ours
On the circle $\frac12v^2 = \frac\mu{2r}$, so $E = -\frac\mu{2r} = -\frac12v^2$. The throw adds about $v\,\delta v$ to the energy. So $|E|$ shrinks by the share $\frac{2\delta v}v$, $a$ grows by this share, and the period by $\frac32$ of it, $\frac{3\delta v}v$. That makes $\frac{3\cdot5560}{7700} = 2.17$ seconds. So the spanner passes the place of the throw $2.17$ seconds *after* the station, and the station is then $16.7$ kilometres ahead. Whoever throws something forwards finds it behind.
:::

:::piece spanner
:::

*Throw it in other directions.* Two of the throws come back into the hand after one round.

:::try scale
**Large and small.** Let a body be attracted to a centre with a force in proportion to $r^k$, where $k$ is any number. Enlarge an orbit by the factor $\lambda$. By which factor must the time be stretched so that the enlarged motion obeys the law, too? Which $k$ have you met?
+++ A hint
If $x(t)$ obeys the law, try $\lambda\,x\left(\frac t\tau\right)$. What is its acceleration, and what does the law demand?
+++ Ours
The acceleration of the enlarged motion is $\frac\lambda{\tau^2}$ times the old one, and the law demands $\lambda^k$ times the old one. So $\tau^2 = \lambda^{1-k}$, and
$$\tau = \lambda^{\frac{1-k}2} .$$
For $k = 1$, the rubber threads, $\tau = 1$: all orbits keep the same time. For $k = 0$, a force of constant size, $\tau = \sqrt\lambda$: four times the height takes twice the time. For $k = -2$, gravity in the sky, $\tau = \lambda^{3/2}$: this is Kepler's third law. For $k > 1$ larger orbits would be *faster*.
:::

:::try tray
**The inventor.** An inventor offers a machine. On a track, balls begin anywhere between $x = 0$ and $x = 1$ metre, with any velocity between $0$ and $1$ metre a second. Hidden forces, which may depend on the place and the time but not on the velocity, steer them so that after one minute *each* of them is within one centimetre of the goal and slower than one centimetre a second. There is no friction. Do you invest?
+++ A hint
How large is the patch of beginnings? And that of the promised ends?
+++ Ours
No. The beginnings fill a square with the area $1$ in the plane of place and velocity. The promised ends lie in a square with the side $0.02$, since place and velocity may each deviate by $0.01$ to both sides. Its area is $0.0004$. Forces that depend on place and time only do not change the area. So at most one part in $2500$ of the beginnings can end as promised. With friction it would be easy. But friction asks how fast the ball is.
:::

## Still open

**Resting figures of bodies.** The triangle of Lagrange turns like a rigid body. For five masses or more, how many figures are there in the plane that can turn like this, if one counts turned and enlarged figures as the same? Are there always only finitely many? Stephen Smale put this among his [problems for the next century](https://en.wikipedia.org/wiki/Smale%27s_problems) in 1998. For four masses the number is known to be finite, and for five Alain Albouy and Vadim Kaloshin proved it in 2012 for almost all masses. In October 2026 [a preprint](https://arxiv.org/abs/2610.16107) claimed it for any five positive masses. For six masses a [first part of a proof](https://arxiv.org/abs/2610.23329) has appeared since, and the rest is announced.

**How rare are the wild escapes?** For four bodies Donald Saari [showed in 1977](https://en.wikipedia.org/wiki/Painlev%C3%A9_conjecture) that the beginnings that end in an escape to infinity in a finite time without a collision fill no volume among all beginnings. One would not meet them by chance. For five and more bodies this is [a conjecture](https://arxiv.org/abs/1307.2645).

:::answer 3
**What does a law of force decide, and what does it leave to the beginning?** Answer for the last time. Distinguish what one body does, what all bodies with the same law share, and what every law must respect.
:::

:::ours
**Our answer.** A law of force says how velocities change. So it leaves the place and the velocity at the beginning free, and if it is smooth enough, it decides everything else from them, for as long as the motion lasts.

One sees what belongs to the law if one sends off a whole handful. Under a constant force the sparks lie on a sphere whose centre falls. Under a force in proportion to the distance they also lie on a sphere, and it closes again. Under gravity they scatter and are all back at the same moment, since the period knows only the energy. In a magnetic field even the fast and the slow ones come home together. The edge of the region that they reach belongs to the law as well, and to the common speed: a bell, an ellipse.

From the motions one can go back to the law, but not always all the way. The periods of a valley tell its widths and not its shape.

And some things hold for every law in which the force depends on place and time alone. The patch of beginnings keeps its area. So no such law can make all balls of a tray lie still in a small bowl, and in a bounded region something always comes back. Where the force is not smooth, the same beginning can have several futures. And no arrangement of fixed charges makes a hollow of the energy in the empty space between them.
:::

:::found
- The falling sphere of sparks and the bell above it
- Sparks on rubber threads that meet at the opposite point, whatever their way
- The Moon that falls like the apple, the circle of its velocities, and the pieces of a satellite that come home together
- Valleys that no clock can tell apart
- A pull to the east that drives to the north
- The patch of beginnings that keeps its area under every kick
- A body that sets off without a cause, and the hollow that no charges can make
:::
