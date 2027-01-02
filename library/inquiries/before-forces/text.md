title: The hat in the river
question: What is settled about a motion before any force is named?
design: before-forces
needs: uniform motion and velocity, momentum and kinetic energy, linear equations with two unknowns, scalar product and right angles in space, cosine and its addition formula, powers and logarithms, continuity
colour: #0e5a6b
form: chapters

# The hat in the river
@ Who is at rest?

A man rows up a river. Under a bridge the wind takes his hat. It falls into the water, and he does not notice. A quarter of an hour later he puts his hand to his head, turns round at once, and rows back with the same effort. He catches the hat two kilometres below the bridge.

*How fast is the river?*

There seems to be too little to go by. We know nothing about how fast he rows. One can write down equations with two unknown speeds, and it works. But try first to do it without any.

:::try hat
How long after he has turned does he reach the hat? How fast is the river?
+++ A hint
Who in this story does not move?
+++ Another hint
Imagine a fog in which one cannot see the banks. There is only water, a boat and a hat.
+++ Ours
Seen from the water, the hat lies still where it fell. The man rows away from it for a quarter of an hour. The same effort takes him back at the same speed *through the water*, so he needs another quarter of an hour. That is half an hour in all.

In this half hour the bridge and the hat have moved two kilometres apart. So the river flows at four kilometres an hour. How fast he rows cannot be known, and does not matter, as long as he moves upwards through the water at all.
:::

:::piece river
:::

*Choose who is at rest, and let the time run.* The three pictures show the same afternoon. In one of them it is hardly a puzzle any more.

What have we done? We have added the same velocity to everything: to the boat, to the hat, to the bridge and the banks. It is a change in how the story is told, and not in the story. Some things in the telling are different now. The path of the boat is, and its speed, and the answer to the question who is at rest. Others are the same for every teller. The *time between two events* is the same. So is the fact that *two things meet*. And so is the *difference* of two velocities, since what is added to both drops out.

This is a freedom, and it costs nothing. We shall see that it is worth a great deal. Here is a first case where it saves money.

:::try rain
It rains straight down, evenly, and you have to cross a square. Take yourself for a box, with a front of area $A$ and a top of area $B$. The square is $D$ wide, you go at the speed $v$, and the drops fall at the speed $w$. Does it help to run? How wet do you get at the least?
+++ A hint
Tell it as one who falls with the rain. Then the drops hang still in the air.
+++ Another hint
You move through drops at rest, forwards at the speed $v$ and upwards at the speed $w$. Which space does your front sweep out? And your top?
+++ Ours
The crossing takes the time $\frac Dv$. Among drops at rest your front sweeps out the volume $A \cdot v \cdot \frac Dv = AD$, and your top the volume $B \cdot w \cdot \frac Dv$. You collect all drops that hung there. So the water is in proportion to
$$AD + \frac{BwD}v .$$
Running helps, since the second part shrinks. But the first part does not depend on the speed at all. *Whoever crosses the square carries off the drops of a tunnel as wide as they are*, however fast they run.
:::

:::try wind
Now there is a wind from behind. It carries the drops forwards with the speed $u$. What is the best speed?
+++ A hint
How fast do you move forwards, as seen from the drops? If you are slower than they are, it is your back that gets wet. It has the area $A$ too.
+++ Ours
From the drops you move forwards at the speed $v - u$. So front or back collect $A\,|v - u|\,\frac Dv$, and the top $Bw\,\frac Dv$ as before.

If you are slower than the wind, the sum is $D\left(\frac{Au + Bw}v - A\right)$, and it falls when $v$ grows. If you are faster, it is $D\left(A + \frac{Bw - Au}v\right)$. This falls when $v$ grows if $Bw > Au$, and rises if $Bw < Au$. So with a strong wind, when $Au > Bw$, the best speed is *exactly that of the wind*. Then the front and the back stay dry. With a weak wind run as fast as you can.
:::

A captain sees the lights of another ship at night. Both go straight on at constant speeds, and nobody knows either speed. Yet sailors have a rule that tells whether the ships will collide.

:::try bearing
Find it. What does the captain see in the time before a collision?
+++ A hint
Sit still on the first ship. How does the other one move?
+++ Ours
From the first ship, which we take to be at rest, the other one moves on a straight line at constant velocity. If they are to meet, this line leads through the first ship. So the light stays *in the same direction* all the time and only becomes brighter. If the direction changes, the line passes by, and there will be no collision, as long as nobody turns the wheel. (Ships have a length, so near misses need more care.)
:::

:::answer 0
A first answer, however rough. **What is settled about a motion before any force is named?** So far nobody has asked why anything moves, or what pushes it. What have we known all the same, and where did it come from?
:::

# Four walkers
@ Can a meeting be forced by other meetings?

Four straight roads cross a wide plain. No two of them are parallel, and no three pass through one point. On each road somebody walks, each with a constant speed, and they have always walked and always will. Call them $A$, $B$, $C$ and $D$.

$A$ and $B$ meet. $C$ meets both of them, at different places of course. $D$ also meets both $A$ and $B$. *What about $C$ and $D$?* Their roads cross somewhere. But will they be there at the same moment?

:::piece walkers
:::

*Three of the walkers have met. Now send out $D$.* You can choose where $D$ is at the time $0$, and how fast $D$ goes. Try to make $D$ meet $A$ and $B$. Then look at the last line.

:::try fourwalkers
What did you see, and why must it be so?
+++ A hint
Remember the hat. Whom would you like to be at rest?
+++ Another hint
Take $A$ to be at rest at a point $O$. Where do the other three walk, and where do they all pass?
+++ Ours
Tell it as $A$. Then $A$ rests at a point $O$, and the others still move on straight lines at constant velocities. None of these velocities is $0$, since equal velocities would mean parallel roads. All three pass through $O$, because each of them meets $A$.

$B$ and $C$ meet, but not at $O$. For then $A$, $B$ and $C$ would be together at one moment, and there would be a point on three roads. So the paths of $B$ and $C$, as $A$ sees them, have *two* points in common: $O$ and the place where the two meet. Therefore they are the same line. For the same reason $D$ walks on this line too.

So $C$ and $D$ walk, as $A$ sees them, on one and the same line. Two walkers on one line meet unless they have the same velocity. But equal velocities would mean parallel roads. So they meet.
:::

:::law Four walkers
Let four points move in the plane with constant velocities other than $0$, on four lines of which no two are parallel and no three pass through one point. If $A$ meets $B$, and $C$ and $D$ each meet both $A$ and $B$, then $C$ and $D$ meet.
:::

Nothing here was calculated. We had only to look from the right place. From above it looks like a miracle that $C$ and $D$ arrive at their crossing together. For $A$ it is no miracle at all, because the whole plain has become a single line.

There is a second way to see it, and it needs no walker. Add the time as a third direction, pointing up. Then each walk becomes a straight line in space, and two people meet exactly if their lines have a common point.

:::try upwards
Prove the law with these lines in space.
+++ A hint
Two lines that cross lie in one plane.
+++ Ours
The lines of $A$ and $B$ cross, so they lie in one plane $E$. The line of $C$ meets both of them, in two different points, since no point lies on three roads. So it has two points in $E$, and it lies in $E$. The line of $D$ does as well. Two lines in one plane cross unless they are parallel. If the lines of $C$ and $D$ were parallel, the two would have the same velocity, and their roads would be parallel.
:::

This picture shows what an observer is. A different teller, who moves uniformly, leaves the lines straight and their crossings where they are, and only *leans the time axis over*. What the walkers can agree on is what does not depend on the axis: which lines meet, which lie in one plane.

:::try crowd
Ten walkers are on ten roads, no two parallel, no three through one point. How many meetings must one check to be sure that everybody meets everybody? There are $45$ pairs.
+++ A hint
Choose two who meet.
+++ Ours
$17$ are enough. Check that $A$ and $B$ meet, and that each of the other eight meets both $A$ and $B$. That is $1 + 2 \cdot 8$. By the law any two of the eight then meet.

And $16$ are never enough, whichever one chooses. Ask *when* somebody is at a given place of the road: the time is a function $\alpha + \beta s$ of the place $s$. So the ten walkers together have $20$ numbers. Two of them meet if both are at the crossing of their roads at the same time, and that is *one* linear equation between these numbers. That all of them meet means that the ten lines in space lie in one plane, and this leaves three numbers free, those of the plane. But $16$ linear equations with the right side $0$ leave at least $20 - 16 = 4$ free. So there are walks that satisfy them and miss some other meeting. (If in such a solution some $\beta$ is $0$, add a solution in which all meet and no $\beta$ is $0$, taken large enough.)
:::

# Ants on a stick
@ Who is who?

A stick is one metre long, and a hundred ants run on it. Each runs at one centimetre a second, to the left or to the right. When two ants meet, both turn round at once and run back at the same speed. At the ends of the stick they fall off.

*How long can it take until the stick is empty?*

:::piece ants
:::

*Press an ant to turn it round before the start, and let them run.* Then look again, with other eyes: choose the second way of colouring.

:::try fall
What is the longest time, for a hundred ants or for a thousand? Where do the ants have to stand?
+++ A hint
Suppose that you are short-sighted, and all ants look the same to you. What do you see when two of them meet?
+++ Ours
You see two ants run towards each other, and then two ants run away from each other. It looks *exactly* as if they had run through each other. And if they run through each other, each point just runs on to its end of the stick. So after at most $100$ seconds the stick is empty. It takes the full time if there is an ant at one end that starts towards the other. The number of ants does not matter.
:::

The first freedom was to choose who is at rest. Here is a second one: *to choose who is who*. Nothing on the stick changes if two ants exchange their names at the moment when they meet. In the new way of telling, nobody ever turns round.

Of course it does matter which ant is which, if you ask about one of them. But then there is one more thing that we know. The ants never pass each other, so *their order on the stick stays the same*.

:::try which
On the stick there are $r$ ants that start to the left and $s$ that start to the right. Which of them fall off on the left? How often do two ants meet in all?
+++ A hint
How many *points* leave the stick on the left, if they run through each other?
+++ Ours
In the second way of telling, the $r$ points that start to the left leave on the left. So $r$ ants fall off there. As the order stays the same, they are the first $r$ ants from the left, whichever way they looked at the start.

Two points meet exactly if the left one of them runs to the right and the right one to the left. So the number of meetings is the number of such pairs. They all meet on the stick, since they meet before either of them can reach its end.
:::

Now bend the stick into a ring, so that nobody can fall off.

:::try ring
On a ring there are $n$ ants. One round would take a minute. Show that after a minute there is again an ant at each of the places where one stood at the beginning, and that each ant has moved on by the same number of places. By how many? When is everybody surely at home?
+++ A hint
After a minute, each *point* is back where it started. And the order of the ants round the ring has not changed.
+++ Another hint
Add up the ways of all ants, with a sign for the direction.
+++ Ours
Let the points run through each other. After a minute each of them has made one round. So the same places are taken, with the same directions. The ants themselves have kept their order. So if one ant has moved on by $k$ places, all have.

To find $k$, add up all ways, clockwise as positive. At each moment the sum of all the velocities is the same, $p - q$ times the speed, if $p$ ants begin clockwise and $q$ the other way: in a meeting one ant turns this way and the other that way. So all ways together are $p - q$ rounds. But if each ant moves on by $k$ of the $n$ places, all ways together are $k$ rounds. For the gaps from each place to the $k$-th place after it, added up over all $n$ places, cover the ring $k$ times. So $k = p - q$.

After $n$ minutes each has moved on by $n(p - q)$ places, that is, by whole rounds, and everybody is at home.
:::

:::law Ants on a ring
Let $n$ ants run on a ring at equal speeds, $p$ of them clockwise and $q$ of them the other way at the start, and let them turn round when they meet. After the time of one round each ant is at the starting place of the ant that stood $p - q$ places further on, counted clockwise, and it runs in the direction in which that ant started.
:::

This is true for more than ants. When two *equal* balls collide head on and nothing is lost, they exchange their velocities. That is what the ants do, with any two velocities. So a row of equal balls on a line can be told as a row of points that run through each other, each with a velocity that never changes.

:::try rowofballs
There are $n$ equal balls on a line, with any velocities, and no two ever lose anything when they collide. Three never collide at one moment. How many collisions can there be at most? And how do the balls move when all is over?
+++ Ours
In the second way of telling there are $n$ points with constant velocities on a line. Two of them meet at most once. So there are at most $\frac{n(n-1)}2$ collisions, and this happens if the fastest starts on the left, then the next one, and so on.

When all is over, no two will meet any more. So the velocities do not decrease from left to right: the slowest on the left, the fastest on the right. The collisions have *sorted* the velocities, and nobody has told them how.
:::

:::answer 1
**What is settled about a motion before any force is named?** We know two freedoms now: to choose who is at rest, and to choose who is who. How does one get from a freedom of the teller to a law for the thing told?
:::

# Three balls
@ What does a collision not know?

So far the balls were equal. What do we know about others? Let the masses be $m_i$ and the velocities $v_i$, and let nobody be better placed than anybody else to say how much energy is lost. An observer who moves with the velocity $u$ finds the energies $\frac12m_i(v_i - u)^2 = \frac12m_iv_i^2 - um_iv_i + \frac12m_iu^2$. If the loss is the same number for every $u$, then the sum of the $m_iv_i$ has not changed: this is the *momentum*. If moreover nothing is lost, the sum of the $m_iv_i^2$ has not changed either. For two balls on a line these two equations settle everything, as we shall see in a moment. So one expects that for three balls it does too.

On many desks stands a toy with five steel balls on threads. If you lift one and let it go, one flies off at the other end. Lift two, and two fly off. "That is what momentum and energy demand", one often hears.

:::try cradle
Take three equal balls. The first comes with the velocity $1$ and meets the other two, which are at rest and touch each other. Afterwards the velocities are $x$, $y$, $z$. What do momentum and energy say about them? How many results are possible?
+++ A hint
Momentum: $x + y + z = 1$. Energy: $x^2 + y^2 + z^2 = 1$. What is each of these in space?
+++ Another hint
The balls cannot pass through each other, so $x \le y \le z$ afterwards.
+++ Ours
The first equation is a plane, the second a sphere. They meet in a circle, with the middle $\left(\frac13, \frac13, \frac13\right)$. The condition $x \le y \le z$ cuts out a sixth part of it. One end of this arc is $(0, 0, 1)$, the famous one. The other end is $\left(-\frac13, \frac23, \frac23\right)$: the first ball bounces back, and the other two go off together. All points between are possible as well.

So momentum and energy *do not* decide. If you leave a tiny gap between the second and the third ball, there are two collisions, one after the other. Each of them exchanges two velocities, and the result is $(0, 0, 1)$. With touching balls the result depends on how steel gives way when it is pressed. That is a question about forces.
:::

That is a first limit, and a clear one. If nothing is lost, then what all observers must agree on fixes a collision of two bodies on a line, but not one of three at once. So let the collisions come one by one, always two balls at a time. How many can there be? With equal masses three balls collide at most three times, as we have seen. But a light ball between two heavy ones can go to and fro many times.

:::piece wedge
:::

*Make the middle ball lighter.* On the left are the balls. On the right are the same three balls, drawn as *one* point in a corner between two walls. How many collisions can you get?

The picture on the right deserves an explanation, for it is the whole proof. Let the balls have the masses $m_1$, $m_2$, $m_3$ and the places $x_1 \le x_2 \le x_3$. Take the point in space
$$X = \left(\sqrt{m_1}\,x_1,\ \sqrt{m_2}\,x_2,\ \sqrt{m_3}\,x_3\right) .$$
Between two collisions it moves on a straight line at a constant speed. The square of its speed is $m_1v_1^2 + m_2v_2^2 + m_3v_3^2$, and that is twice the energy. A collision of the first two balls happens where $x_1 = x_2$, that is, on a certain plane. It is a wall for the point $X$, since the balls cannot pass. The other pair makes another wall.

:::try mirror
What does the point $X$ do when it comes to a wall?
+++ A hint
Its speed does not change. In which direction does its velocity change? Use the momentum.
+++ Another hint
The wall $x_1 = x_2$ consists of the points $X$ with $\frac{X_1}{\sqrt{m_1}} - \frac{X_2}{\sqrt{m_2}} = 0$. Which direction is perpendicular to it?
+++ Ours
Let the first ball gain the momentum $p$. Then the second one loses it: $m_1$ times the change of $v_1$ is $p$, and $m_2$ times the change of $v_2$ is $-p$. So the velocity of $X$ changes by
$$\left(\frac p{\sqrt{m_1}},\ -\frac p{\sqrt{m_2}},\ 0\right) .$$
This is perpendicular to the wall. The part of the velocity along the wall does not change, and the length of the whole does not either. So the part across the wall keeps its size. It must turn round, since the ball cannot go through. *The point is reflected like light in a mirror.*
:::

Momentum and energy together are the law of the mirror. Three balls are one ray of light.

The two walls cross in the line on which $x_1 = x_2 = x_3$. If one looks along this line, one sees a corner between two mirrors, with some angle $\alpha$ at the tip. In a kaleidoscope one does not follow the ray round all its corners. One lets it run straight on, and *reflects the room instead*.

:::try unfold
Show that the ray meets the walls at most $\left\lceil\frac{180^\circ}\alpha\right\rceil$ times, if it does not run into the tip. ($\lceil z\rceil$ is the least whole number that is not smaller than $z$.) Show also that this number occurs.
+++ A hint
Lay copies of the corner side by side around the tip, each the mirror image of its neighbour. What becomes of the path?
+++ Another hint
Stand at the tip and watch a point that runs along a straight line past you, from the far past to the far future. Through which angle do you turn?
+++ Ours
At each wall reflect the corner, and not the ray. Then the ray is a straight line, and the walls are rays from the tip at the angles $0, \alpha, 2\alpha, \dots$ Somebody at the tip who follows the point turns through less than $180^\circ$ in all, and through as near to $180^\circ$ as one likes. So the point crosses those walls whose directions lie within an open half turn. If two neighbouring walls differ by $\alpha$, at most $\left\lceil\frac{180^\circ}\alpha\right\rceil$ of them fit into it. If one of them lies just after the beginning of the half turn, there are so many.
:::

:::try angle
How large is $\alpha$? Show that $\cos\alpha = \sqrt{\dfrac{m_1m_3}{(m_1 + m_2)(m_2 + m_3)}}$.
+++ A hint
The angle between two planes can be read from arrows perpendicular to them. Take both arrows pointing into the corner.
+++ Ours
Into the corner point $a = \left(-\frac1{\sqrt{m_1}}, \frac1{\sqrt{m_2}}, 0\right)$ and $b = \left(0, -\frac1{\sqrt{m_2}}, \frac1{\sqrt{m_3}}\right)$. Their scalar product is $-\frac1{m_2}$, and their lengths are $\sqrt{\frac{m_1 + m_2}{m_1m_2}}$ and $\sqrt{\frac{m_2 + m_3}{m_2m_3}}$. So the cosine of the angle between them is $-\sqrt{\frac{m_1m_3}{(m_1+m_2)(m_2+m_3)}}$. The angle of the corner and the angle between these two arrows add up to $180^\circ$. So $\cos\alpha$ is the same number without the minus sign.
:::

:::law Three balls on a line
Three balls with the masses $m_1$, $m_2$, $m_3$, in this order on a line, collide two at a time and lose nothing. Let $\alpha$ be the angle between $0^\circ$ and $90^\circ$ with $\cos\alpha = \sqrt{\frac{m_1m_3}{(m_1+m_2)(m_2+m_3)}}$. Then there are at most $\left\lceil\frac{180^\circ}\alpha\right\rceil$ collisions, and for suitable beginnings there are so many.
:::

For equal masses $\cos\alpha = \frac12$, so $\alpha = 60^\circ$ and there are three. If the middle ball has a hundredth of the mass of its neighbours, the angle is about $8.1^\circ$ and the number is $23$. And as $\alpha$ is always less than $90^\circ$, three collisions are possible for *any* three masses.

:::read R:dev.phys.observers.elastic.from-a-boat | What does a collision keep?
There a small ball on a large one flies nearly nine times as high as it fell. If the last of our three balls is made ever heavier, it becomes a wall. The reading counts the collisions of two balls and a wall, and the digits of $\pi$ appear.
:::

# Equal arms
@ How do pushes add?

*Pushes* have not occurred yet, and one might think that for them one needs physics. But a good part of what one knows of them was found by people who did nothing but look for what cannot be otherwise.

Take a beam that is supported in the middle, with equal weights at equal distances. It stays level. Why? Because everything on the left is as on the right. There is no reason to sink on one side. Nothing has been measured, and nobody will want to.

Archimedes asked for one thing more. *Two equal weights may be replaced by a weight twice as large in the middle between them, and the other way round, and the beam does not notice.* From these two demands he drew the law of the lever for all weights.

:::try lever
A weight of $3$ kilograms and one of $2$ kilograms hang on a beam, $5$ metres apart. Where must the support be? Use only the two demands.
+++ A hint
Cut the weights into equal small ones, and spread them out until the beam looks the same on both sides.
+++ Another hint
Make six weights of half a kilogram from the first one, and four from the second. Hang them at distances of one metre from each other.
+++ Ours
Replace the $3$ kilograms by six half kilograms, one metre apart, placed evenly about the point where the weight hung. (Do it pair by pair: each pair has its middle there.) They are at the distances $\frac12, \frac32, \frac52$ to both sides. In the same way replace the $2$ kilograms by four, at the distances $\frac12$ and $\frac32$.

Now the last weight of the first group and the first of the second group are $5 - \frac52 - \frac32 = 1$ metre apart. So there are *ten equal weights at equal distances*. The support belongs in the middle of the ten. The row begins $\frac52$ metres to the left of the first weight and is $9$ metres long, so the middle is $\frac92 - \frac52 = 2$ metres to the right of the $3$ kilograms, and $3$ metres from the $2$ kilograms.

With $p$ and $q$ kilograms the same works for all whole numbers $p$ and $q$: the distances are as $q$ to $p$. The heavy one sits near.
:::

This is so beautiful that one should be suspicious. Where did the distances come in? Ernst Mach said in the nineteenth century that the law must already be hidden in the demands. Let us look for the place.

:::try hidden
Suppose that a weight at the distance $x$ from the support counts $f(x)$, where $f$ is some continuous function on the line, positive on one side and negative on the other, and that the beam is level if the sum of what counts is $0$. What does the second demand say about $f$?
+++ Ours
Two equal weights at $x - d$ and $x + d$ count as much as two of them at $x$:
$$f(x - d) + f(x + d) = 2f(x) .$$
So the middle of any piece of the graph lies on the straight line between its ends. A continuous function with this property is $f(x) = ax + b$, and $f(0) = 0$ since a weight above the support does not turn the beam. So the second demand *is* the law of the lever, for the smallest case. The proof has not made something out of nothing. It has shown that from one simple case all others follow.
:::

## Two hands

Now two hands push at one point, each with the force $1$, in directions that make an angle. What do they do together? Everybody has learnt to draw a parallelogram. But why should pushes know anything about parallelograms? Daniel Bernoulli asked in 1728 what one has to believe in order to be sure.

Here is a list. Several pushes at a point are worth as much as one push, their sum.
1. The order and the grouping do not matter.
2. If one turns or mirrors all pushes, the sum is turned or mirrored with them. If all become $k$ times as strong, with $k > 0$, the sum does too.
3. Pushes in the same direction add up like numbers. Two opposite equal ones cancel.
4. Two pushes that are not opposite do not cancel, and the sum of two unit pushes changes continuously with the angle.

There is no word about parallelograms in it.

Let two pushes of strength $1$ make the angles $x$ and $-x$ with a line. If one mirrors everything in the line, the pair is unchanged. So the sum is unchanged too, and points along the line. Call its size $2f(x)$, forwards as positive. We want to know the function $f$. We have $f(0) = 1$, and $f(90^\circ) = 0$.

:::piece pushes
:::

*Four hands, each with the strength $1$.* Group them in two ways, and compare the two results.

:::try fourhands
Four unit pushes have the directions $x + y$, $x - y$, $-x + y$ and $-x - y$. Add them in two ways. Which equation does $f$ satisfy?
+++ A hint
The first two have the middle direction $x$. What is their sum? And the last two?
+++ Ours
The first two are at the angles $\pm y$ from the direction $x$, so they make a push of size $2f(y)$ in the direction $x$. The last two make the same in the direction $-x$. These two together make $2f(y)\cdot 2f(x)$ along the line.

The first and the last are at $\pm(x + y)$ and make $2f(x + y)$. The two others make $2f(x - y)$. So
$$f(x + y) + f(x - y) = 2f(x)f(y) .$$
:::

Whoever has worked with angles knows a function that does this. But is it the only one?

:::try onlycosine
Show that $f(x) = \cos x$ for all angles from $0^\circ$ to $90^\circ$.
+++ A hint
Put $x = y$. What is $f\left(45^\circ\right)$? And $f\left(22.5^\circ\right)$? Where does the fourth demand help?
+++ Another hint
If you know $f$ at the angle $h$, then the equation with $y = h$ gives you $f(2h), f(3h), \dots$ one after the other.
+++ Ours
For angles $x < 90^\circ$ the two pushes are not opposite, so $f(x) \ne 0$. As $f(0) = 1$ and $f$ is continuous, $f(x) > 0$ there. With $x = y$ the equation says $f(2x) + 1 = 2f(x)^2$, so $f(x) = \sqrt{\frac{1 + f(2x)}2}$. The cosine satisfies the same. So, beginning with $f(90^\circ) = 0$, both agree at $45^\circ$, at $22.5^\circ$, and at each $h = \frac{90^\circ}{2^k}$.

Now $f((n+1)h) = 2f(nh)f(h) - f((n-1)h)$, and for the cosine it is the same. So they agree at all multiples of $h$ up to $90^\circ$. These places lie as densely as one likes, and both functions are continuous. So they agree everywhere.
:::

:::law Why pushes add like arrows
If the four demands hold in the plane, then the sum of pushes is the sum of arrows.
:::

:::try parallelogram
Finish the proof. Show first that a push of strength $1$ in the direction $\theta$ is the sum of a push $\cos\theta$ along the first axis and a push $\sin\theta$ along the second.
+++ A hint
Take the push *twice*. Add its mirror image, and take it away again.
+++ Ours
Let $0 < \theta < 90^\circ$. To two pushes in the direction $\theta$ add one in the direction $-\theta$ and one in the direction $180^\circ - \theta$. These are opposite, so they cancel, and nothing has changed. Now group: $\theta$ with $-\theta$ gives $2\cos\theta$ along the first axis. And $\theta$ with $180^\circ - \theta$ is a pair at $\pm(90^\circ - \theta)$ from the second axis, so it gives $2\cos(90^\circ - \theta) = 2\sin\theta$ along it. Halve everything. For the other quarters mirror the axes.

So each push may be replaced by its two parts, and parts along the same axis add up like numbers. That is the addition of arrows.
:::

So whoever accepts four plain sentences about pushes has accepted the parallelogram. Nobody had to say what a push is, or to measure one.

# Eight rowers
@ What do sizes know?

One more freedom is left, and it is so common that one overlooks it. We choose the *units*. If one man writes metres and another feet, they describe the same boat. A law that is true for both can't have any form it likes.

In a rowing race over $2000$ metres, boats with one, two, four or eight rowers start in classes of their own. Eight are faster than one. That is not surprising, since they have eight times the strength. But they also have a larger boat to push. How much faster should they be?

:::try rowers
Let boats with different crews have the same shape, and let each rower bring the same weight and the same power. Suppose that the water resists in proportion to the wet surface and to the square of the speed. How does the speed depend on the number $n$ of rowers?
+++ A hint
How many times as much water does the boat of eight push aside? How many times as large is its wet surface?
+++ Another hint
Power is force times speed.
+++ Ours
The boat pushes aside as much water as it weighs, so the volume under water grows like $n$. As the shape is the same, lengths grow like $n^{1/3}$ and surfaces like $n^{2/3}$. The resistance grows like $n^{2/3}v^2$, and the power that it takes like $n^{2/3}v^3$. The power there is grows like $n$. So $v^3$ grows like $n^{1/3}$, and
$$v \text{ is in proportion to } n^{1/9} .$$
Twice as many rowers are faster by the factor $2^{1/9} = 1.08$, eight per cent.
:::

That is a bold sentence, with a strange exponent, and it comes from nothing but shapes and powers. Thomas McMahon published it in 1971 and compared it with races.

:::piece crews
:::

*Choose the exponent.* The points are the [best times of men over 2000 metres](https://en.wikipedia.org/wiki/List_of_world_best_times_in_rowing) in December 2026. Both scales are such that equal distances mean equal factors, and so a power is a straight line.

:::try races
The best times are $368.50$ seconds for two rowers with one oar each, $337.86$ for four and $317.75$ for eight. A single rower with two oars needs $390.74$. By which power do the first three times fall? What does that say about our assumptions?
+++ Ours
From two rowers to eight the time falls by the factor $\frac{368.50}{317.75} = 1.160$, and $4^{1/9} = 1.167$. The exponent that fits is $\frac{\ln 1.160}{\ln 4} = 0.107$, and we expected $0.111$. This is very close. It does not prove that each assumption is right. Two of them could be wrong in opposite ways. And the single rower does not quite belong to the row, since this is another way of rowing. From one to eight the exponent that fits is $0.099$.
:::

## When must one run?

Walk faster and faster beside a child. At a certain speed the child begins to run, and you still walk. Why?

:::try legs
Suppose that the speed at which walking turns into running depends only on the length $l$ of the leg and on the pull $g$ of the earth, in metres per second per second. What follows? The child's legs are half as long as yours. And on the Moon, where the pull is a sixth of ours?
+++ A hint
Which product of powers of $l$ and $g$ is a speed?
+++ Ours
Only $\sqrt{gl}$ has the unit of a speed. So the change comes at $C\sqrt{gl}$, with one number $C$ for all who are built alike. The child has to run at $\sqrt{\frac12} = 0.71$ of your speed. On the Moon you would have to run at $\sqrt{\frac16} = 0.41$ of your usual speed.

What $C$ is we cannot know in this way. One can measure it: for people it is about $0.7$. A reason why it cannot be larger than $1$ is that in walking the hip goes in an arc round the foot, and a body that is only held by its weight leaves the arc when $\frac{v^2}l$ is greater than $g$. But this already speaks of a force.
:::

So units are a freedom like the others. They give the *form* of a law. What they never give is a pure number, such as $C$. And if there is more than one pure number in the game, a whole function stays open.

:::try model
Shipbuilders test a model that is $25$ times smaller than the ship. The waves that a ship makes depend on its speed $v$, its length $l$ and on $g$. The friction of the water depends on $v$, $l$ and the stickiness of water, a quantity $\nu$ with the unit metre squared per second. At which speed must the model be towed so that it shows what the ship will do?
+++ A hint
A model shows the truth if all pure numbers are the same for both. Which pure number belongs to the waves, which to the friction?
+++ Ours
For the waves it is $\frac{v^2}{gl}$. So $v$ must be five times smaller. For the friction it is $\frac{vl}\nu$. So $v$ must be $25$ times larger. In the same water, and with the same $g$, both cannot be had at once. The model lies, whatever one does. William Froude, for whom the first tank of this kind was built in 1872, towed for the waves and took account of the friction separately.
:::

:::answer 2
**What is settled about a motion before any force is named?** You have seen four freedoms: who is at rest, who is who, how pushes are grouped, and in which units one counts. For each say what it gave, and what it could not give.
:::

# One number is missing
@ Must velocities add?

Everything began with a hat, and with a sentence that sounded like no assumption at all: *add the same velocity to everything*. If the boat moves through the water with $w$ and the water along the bank with $v$, the boat moves along the bank with $v + w$. How do we know?

We know it because we took it for granted that a minute on the bank is a minute on the water, and a metre a metre. Let us not. Let us ask only for what the ship below decks taught us: *whoever moves uniformly is as good an observer as any other.*

On a line, one observer writes $(x, t)$ for the place and the time of an event. Another one moves with the velocity $v$ and writes $(x', t')$ for the same event. At the moment $0$ both are at the same place. We demand:
1. What moves uniformly for one moves uniformly for the other. So the change from $(x, t)$ to $(x', t')$ is given by formulas of the first degree without constant terms.
2. For the second observer the first one moves with $-v$, and the change back is the same formula with $-v$. If one mirrors the line, the formula stays as it is.
3. The change of observer from the first to the second, followed by that from the second to a third, is again such a change.

:::try gamma
The second observer is always at $x' = 0$, and also at $x = vt$. So $x' = \gamma\,(x - vt)$ with some number $\gamma$ that may depend on $v$, but by the mirror not on its sign. We take $\gamma > 0$. Use the way back to find $t'$ for $v \ne 0$.
+++ A hint
The way back is $x = \gamma\,(x' + vt')$. Put the formula for $x'$ into it.
+++ Ours
$x = \gamma^2(x - vt) + \gamma vt'$, so
$$t' = \gamma t - \frac{\gamma^2 - 1}{\gamma v}\,x = \gamma\,(t - \kappa v x) \qquad\text{with}\qquad \kappa = \frac{\gamma^2 - 1}{\gamma^2v^2} .$$
So far $\kappa$ may be a different number for each $v$. If one knows $\kappa$, one knows $\gamma$ too, since $1 - \kappa v^2 = \frac1{\gamma^2}$.
:::

If time is the same for all, then $t' = t$, so $\gamma = 1$ and $\kappa = 0$, and we are back at the river. But nobody has said so. Now use the third demand.

:::try oneconstant
Change from the first observer to one with the velocity $v$, and from there to one who has the velocity $w$ as seen from the second. Show that $\kappa$ is the same for both. What is the velocity of the third observer for the first?
+++ A hint
Put $x' = \gamma_v(x - vt)$ and $t' = \gamma_v(t - \kappa_v v x)$ into $x'' = \gamma_w(x' - wt')$ and $t'' = \gamma_w(t' - \kappa_w w x')$.
+++ Another hint
In a change of observer the factor of $x$ in the first formula is the same as the factor of $t$ in the second. Both are $\gamma$.
+++ Ours
One gets
$$\begin{aligned}x'' &= \gamma_v\gamma_w\bigl((1 + \kappa_v vw)\,x - (v + w)\,t\bigr),\\ t'' &= \gamma_v\gamma_w\bigl((1 + \kappa_w vw)\,t - (\kappa_v v + \kappa_w w)\,x\bigr).\end{aligned}$$
This must be a change of observer again. So the factor of $x$ in the first line equals that of $t$ in the second, $\kappa_v vw = \kappa_w vw$. As $v$ and $w$ are not $0$, $\kappa_v = \kappa_w$. *There is one number $K$ for all.*

The third observer is where $x'' = 0$, that is, at $x = \frac{v + w}{1 + Kvw}\,t$.
:::

:::law One number is left
If the three demands hold for a set of velocities, then there is one number $K$, the same for all of these velocities other than $0$, such that
$$x' = \gamma\,(x - vt), \qquad t' = \gamma\,(t - Kvx), \qquad \gamma = \frac1{\sqrt{1 - Kv^2}} .$$
The velocities $v$ and $w$, one after the other, give
$$\frac{v + w}{1 + Kvw} .$$
:::

So $v + w$ was not a matter of course. It was the case $K = 0$ of a law with an open place. Wladimir Ignatowski found this in 1910, five years after Einstein's paper on relativity. Einstein had demanded that light has the same speed for everybody. In this argument light does not occur at all.

:::piece speeds
:::

*Choose $K$ and add velocities.* The units are such that $K$ is $1$, $0$ or $-1$.

:::try threeworlds
What happens for $K > 0$ if one adds one velocity to another again and again? What happens for $K < 0$?
+++ A hint
Let $c = \frac1{\sqrt K}$ for $K > 0$. What is $c$ added to $w$? For $K = -1$ add $1$ and $1$.
+++ Ours
For $K > 0$ we have $\frac{c + w}{1 + \frac wc} = c$. *The velocity $c$ is the same for all.* And if $v$ and $w$ are smaller than $c$ in size, so is their sum, because
$$1 - \frac{v + w}{1 + Kvw}\cdot\frac1c = \frac{\left(1 - \frac vc\right)\left(1 - \frac wc\right)}{1 + \frac{vw}{c^2}} > 0,$$
and in the same way on the other side. One comes closer and closer to $c$ and never reaches it.

For $K = -1$ the sum of $1$ and $1$ is not defined, since $1 + Kvw = 0$. And $2$ added to $2$ is $\frac4{1 - 4} = -\frac43$. Two steps forwards make a step backwards. The rule is that for the tangent of a sum of angles, and time is one more direction in which one can turn round. There would be observers for whom your tomorrow lies before your yesterday. We exclude it, but not by logic: it is not the world that we know.
:::

Now logic is at its end. $K$ could be $0$, and it could be positive. *One has to look.* And here is the best surprise: it can be seen in a pipe with running water.

:::try fizeau
In water at rest light runs with $w = 225\,000$ kilometres a second. In 1851 Hippolyte Fizeau sent it through water that flowed at some metres a second. If velocities add up, all of the speed $v$ of the water should be added to $w$. He found that only a part of it was added, in agreement with the share $0.43$ that Augustin Fresnel had predicted. How large is $K$? What is the speed that is the same for everybody?
+++ A hint
By how much does $\frac{w + v}{1 + Kvw}$ exceed $w$, if $v$ is tiny?
+++ Ours
The excess is $\frac{w + v}{1 + Kvw} - w = \frac{v\,(1 - Kw^2)}{1 + Kvw}$, and for tiny $v$ this is nearly $v\,(1 - Kw^2)$. So $1 - Kw^2 = 0.43$, and $Kw^2 = 0.57$. Then $\frac1{\sqrt K} = \frac w{\sqrt{0.57}} = \frac{225\,000}{0.755} = 298\,000$ kilometres a second.

So from slow water one can read that there is a greatest speed, and how large it is. It is, within the errors, the speed of light in empty space.
:::

Fizeau did not read it in this way. In his time one spoke of an ether that the water drags along a little. The velocity law [is now told as a fact about space and time](A:geo.spacetime.velocities).

Was our solution for the hat wrong? The river flows at about a metre a second and the boat a little faster. The correction $Kvw$ is about $10^{-17}$. The man will not mind.

# Your turn
@ Which freedom does one use?

In each of these problems there is a place, a name, a grouping or a unit from which it is nearly solved. Open the hints late.

## Four problems

:::try rider
**The messenger.** A column of soldiers one kilometre long marches at a steady speed. A messenger rides from the last man to the first, turns at once, and rides back to the last man, always at the same speed. In the meantime the column has advanced by one kilometre. How far has the messenger ridden?
+++ A hint
March with the column. Count the speed of the column as $1$.
+++ Ours
Let the messenger be $r$ times as fast as the column. As seen from the column, the way out goes with the speed $r - 1$ and the way back with $r + 1$. The unit of time is the one in which the column advances one kilometre, and this is the time of the whole ride. So $\frac1{r-1} + \frac1{r+1} = 1$, which is $r^2 - 2r - 1 = 0$. So $r = 1 + \sqrt2$, and the messenger has ridden $2.41$ kilometres.
:::

:::try chain
**The chain on the prism.** Two slopes lead up to the same edge. The left one is two metres long, the right one only one. A weight lies on each of them, and a rope over the edge joins them. Without friction, when do they balance? Simon Stevin answered this in 1586 with a closed chain.
+++ A hint
Lay a heavy endless chain round the whole prism, so that the rest hangs down freely below. Can it begin to run?
+++ Ours
If the chain began to run, it would look a moment later exactly as before. So it would run for ever, by itself. We take it that this does not happen. So it rests. The part that hangs down is the same on both sides, by the mirror, and pulls equally at both ends. One can take it away. So what lies on the left, two metres of chain, balances one metre on the right. *Weights balance if they are as the lengths of the slopes*, here two to one.

The assumption that nothing runs for ever by itself is one about nature. It is a cheap one, and it has given a law with numbers in it.
:::

:::try wall
**Balls and a wall.** On a line there are $n$ equal balls, and on the left a wall. Nothing is lost. How often can it knock at most, counting the knocks of two balls and those at the wall?
+++ A hint
Let the balls run through each other. What does the wall do? Reflect the room.
+++ Another hint
Give each point a twin behind the wall, its mirror image.
+++ Ours
In the second way of telling there are $n$ points that run through each other and only turn round at the wall. A point with its place $a$ at the time $0$ is at the distance $|a + vt|$ from the wall. It meets the wall at most once. Two of them, $|a + vt|$ and $|b + wt|$, are at the same place when $a + vt = b + wt$ or $a + vt = -(b + wt)$. As the two points are different, these are at most two moments. So there are at most
$$n + 2\cdot\frac{n(n-1)}2 = n^2$$
knocks. All of them happen if every ball runs towards the wall at the start and those further away are faster, provided that no two of these knocks fall together. For if $0 < a < b$, and the speeds towards the wall are $s < r$, then the two moments are $\frac{b - a}{r - s}$ and $\frac{b + a}{r + s}$, both after the start.
:::

:::try goose
**The goose.** A cookery book says how long a goose of three kilograms must stay in the oven. Yours has six. The heat creeps into the meat, and how fast it does so is a quantity with the unit square metre per second, the same for all geese. How much longer do you need? What is wrong with a rule of so many minutes for each kilogram?
+++ A hint
How do you make a time from a length and a number of square metres per second?
+++ Ours
From the length $l$ and the quantity $a$ one gets only one time, $\frac{l^2}a$. If the geese have the same shape, the same oven and the same temperature at the end, the time is a constant times this. And $l$ grows like the cube root of the weight. So the time grows like the power $\frac23$: for twice the weight it is $2^{2/3} = 1.59$ times as long, and not twice. A rule by the kilogram burns the large goose or leaves the small one raw.
:::

## Still open

**Balls in space.** On a line three equal balls collide at most three times, and $n$ of them at most $\frac{n(n-1)}2$ times. In space balls can meet, part and meet again. For three equal balls [the largest number is four](https://arxiv.org/abs/1809.02800). For four equal balls we have found no paper that knows it. That there is a bound at all, for any number of balls and any masses, was proved in 1998 by Dmitri Burago, Serge Ferleger and Alexey Kononenko. How fast does it grow? Burago and Sergei Ivanov found beginnings in space for which the number of collisions is exponential in the number of balls, and a preprint by Hongda Qiu from October 2026 says [the same for discs in the plane](https://arxiv.org/abs/2610.14282). The proof of the bound on a line was a picture with mirrors. In space the walls are curved, and the ray can no longer be laid out straight.

**The numbers themselves.** Units give the form of a law and leave pure numbers open. Some of them can be calculated later, when one knows the forces. But a few pure numbers of nature are only measured, such as the ratio of the mass of the proton to that of the electron, which is about $1836.15$. Whether there is a reason for them, and whether one more freedom has been overlooked that would fix them, is not known.

:::answer 3
**What is settled about a motion before any force is named?** Answer for the last time. Say where such knowledge comes from, how far it reaches, and how one notices that it has come to its end.
:::

:::ours
**Our answer.** Whoever describes a motion has freedoms. One chooses who is at rest, who bears which name, how things are grouped, in which units one counts. What is true must be true in each telling. So the description that makes a thing simple decides also about the ones that make it hard. In this way we know that a sixth meeting follows from five others, that a hundred ants are gone after a hundred seconds, how often three balls can collide on a line, how the parts of a beam balance, that pushes add like arrows, and by which power of the crew a boat gets faster.

None of this comes from nothing. Each time there was a sentence about nature that we believed: that the beam does not notice an exchange, that nothing runs for ever by itself, that only these quantities matter, that every uniform observer is as good as another. The argument carries such a sentence from the simplest case to all others, and it shows which sentence is to blame if the result is wrong.

And one sees the end coming. It is where the freedoms are used up and something is still open: an arc of possible results when three balls touch, a pure number like the $C$ of the walkers, a whole function when there are two pure numbers, the constant $K$ in the law for velocities. There one has to measure, or to say what the forces are.
:::

:::found
- Who is at rest, in a river, in the rain, among four walkers
- Who is who, for ants, balls and their collisions with a wall
- Three balls as one ray of light between two mirrors, and what momentum and energy leave open
- The law of the lever and the addition of arrows from a few plain demands
- The power $\frac19$ of the rowers, and why a model ship cannot be right in everything
- The one number that no thought gives, and how it was seen in running water
:::
