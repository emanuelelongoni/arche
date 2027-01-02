title: Back where it began
question: What does a closed line remember?
design: loops-first
needs: continuous functions, and that they take every value in between; angles; a little calculation with remainders; for one proof, derivatives and integrals of continuous functions
colour: #6b4a8c
form: chapters

# A pencil on the table
@ Is it inside or outside?

Take a pencil. Draw a line without lifting the pencil, as wild as you like, and come back to the point where you began. The line may cross itself. Now make a dot somewhere beside the line. Is the dot inside or outside?

For a ring this is a good question. For your line it is not. The pencil may have gone round the dot three times, or twice to the left and once to the right. So let us ask for a number.

:::answer 0
Before you calculate anything, a first answer. **What does a closed line remember?** Suppose that somebody may push your line about on the table while you look away. What could you recognise it by?
:::

Stand on the dot, and turn your head so that you always look at the tip of the pencil. When the line is finished, you look in the same direction as at the beginning. So you have turned by a whole number of rounds. A round to the left, against the clock, counts as $+1$, and a round to the right as $-1$.

:::piece draw
:::

*Draw a line of your own, or take one of the others.* A number in a region belongs to all dots of this region. Small regions may stay without one. Keep a line that you like. You will meet it again.

:::law The numbers of the regions
In one region the number is the same everywhere. Step over the line at a place that the pencil passes only once, from its right side to its left side. Then the number grows by $1$. Far outside the number is $0$.
:::

Far outside the whole line is seen in a small angle, and nobody has to turn round. As long as the dot does not touch the line, the direction to the pencil depends on the dot without jumps, and a whole number cannot change a little. And at a step over the line just one passage is counted differently.

:::read R:dev.ana.complex.winding.never-a-half | How can an integral take only whole numbers as values?
Three reasons why the number is whole, and how to count it along a ray.
:::

:::read R:dev.top.turns.zero-inside.five-rounds | What can a turning number prove?
A number that cannot change a little forces every polynomial that is not constant to have a complex zero.
:::

In the next tasks the line crosses itself only finitely often. In each crossing just two passages meet, and they do cross and not only touch. No piece of the line is drawn twice. And let the line consist of finitely many straight pieces, its sides.

:::try gap
Can there be a line with a region that has the number $2$, and without any region that has the number $1$?
+++ A hint
Walk from this region to the far outside.
+++ Ours
No. Walk straight from a dot in the region with the number $2$ to a place far outside. Choose the direction such that the way meets no corner and no crossing of the line, and runs along no side. Only finitely many directions are excluded. So the way steps over the line only finitely often, and each time over one side. At each step over the line the number changes by exactly $1$, up or down. At the end it is $0$. Whoever goes from $2$ to $0$ in steps of size $1$ comes through $1$.
:::

:::try chess
Colour the regions of your line with two colours, so that two regions with a common piece of border always have different colours. Does this work for every line?
+++ A hint
You have already written a number into each region.
+++ Ours
It always works. Give one colour to the even numbers and the other one to the odd numbers. On the two sides of a piece of the line the numbers differ by $1$, so one is even and the other one is odd.
:::

:::try fewest
A line goes round some dot $n$ times, $n \ge 1$. Show that it crosses itself at least $n - 1$ times. You may use that a line that does not meet itself goes round each dot at most once.
+++ A hint
At a crossing the pencil arrives twice and leaves twice. Can you let it leave differently?
+++ Another hint
Exchange the two ways out at each crossing. The line falls into several closed lines.
+++ Ours
At a crossing the pencil arrives on the way $1$ and goes on, and later it arrives on the way $2$ and goes on. Let whoever arrives on the way $1$ go on where the way $2$ goes on, and the reverse. The same pieces are run through in the same directions, but now they form two closed lines in the place of one. If one draws the two corners a little apart, the crossing is gone.

Do this at each of the $d$ crossings. At each of them two pieces are joined in a new way, so the number of closed lines grows by at most $1$. At the end there are at most $d + 1$ closed lines, and none of them crosses itself. Each of them goes round the dot at most once. Together they turn your head as often as the old line did, since the same pieces are run through. So $n \le d + 1$.

A snail with $n$ rounds, whose end is led back to the beginning straight across the rounds, has exactly $n - 1$ crossings. So the bound cannot be better.
:::

## What the rim knows

A surveyor walks once round a field and never enters it. In the end the surveyor can say how large it is.

:::try area
A closed line consists of straight pieces from $P_1$ to $P_2$, from $P_2$ to $P_3$ and so on, and from $P_m$ back to $P_1$. Let $P_i = (x_i, y_i)$, and let $P_{m+1} = P_1$. Show that
$$\tfrac12\sum_{i=1}^m\left(x_iy_{i+1} - x_{i+1}y_i\right)$$
is the area of all regions, each one counted with its number.
+++ A hint
One summand is the area of the triangle with the corners $0$, $P_i$ and $P_{i+1}$, with a sign.
+++ Another hint
Take a point $a$, and draw a ray from $a$ that leads straight away from $0$. Which sides does it meet?
+++ Ours
The number $\frac12(x_iy_{i+1} - x_{i+1}y_i)$ is the area of the triangle $0P_iP_{i+1}$, with a plus sign if the side from $P_i$ to $P_{i+1}$ goes to the left as seen from $0$, and with a minus sign if it goes to the right.

Let $a$ be a point that lies on no line through $0$ and a corner other than $0$, and on no line through two neighbouring corners, and let $a \ne 0$. Draw the ray from $a$ that leads straight away from $0$. It meets the side from $P_i$ to $P_{i+1}$ exactly if $a$ lies in the triangle $0P_iP_{i+1}$. As $0$ and $a$ lie on one line with the ray, the side crosses the ray to the left as seen from $a$ exactly if it does so as seen from $0$. The number of $a$ is the number of crossings of the ray to the left, less the number of crossings to the right, and if several sides cross the ray at one place, each of them counts. For stand on $a$ and look at the pencil. One looks along the ray exactly at these crossings. From one crossing to the next to the same side one makes a whole round, and two that follow each other to opposite sides cancel. So the number of $a$ is the number of triangles with a plus sign that contain $a$, less the number of those with a minus sign.

This holds for all points $a$ except for those on finitely many straight lines, and these have no area. So the sum of the areas of the triangles, with their signs, counts each region with its number.
:::

So the line remembers an area, and one need not look at anything but the line. In 1854 Jakob Amsler [built an instrument](https://en.wikipedia.org/wiki/Planimeter) that does this. One leads a pin once round a lake on the map, and reads the area off a small wheel.

But this is a delicate memory. If somebody moves the corners of such a line a little, the area changes a little. The number of a dot is of another kind. It stays *exactly* the same, until the line touches the dot. From now on we look for such things.

# Where the pencil looks
@ Can one iron an eight until it is a ring?

Now draw as a car drives. The pencil never stands still, and its speed and its direction change without jumps, also at the place where the end meets the beginning. Let us call such a line *smooth*. This time nobody stands on a dot. Look only at the direction in which the pencil moves. At the end it is the same as at the beginning. So this direction, too, has turned by a whole number of rounds. This is the *turning number* of the line.

:::piece turn
:::

*Send the pencil round.* The arrow shows where it is going, and the dial how far the arrow has turned. At the end the whole way is marked. Can you draw a line with the turning number $3$? And one with $-1$?

:::try kinds
Find for each whole number a smooth closed line with this turning number. What does a small loop add to a line?
+++ A hint
Drive round a roundabout before you go on.
+++ Ours
A small loop to the left turns the direction once more to the left. It adds $1$. A small loop to the right adds $-1$. A ring that is run through against the clock has the turning number $1$. With $k - 1$ small loops to the left it has the number $k$, for $k \ge 1$. An eight turns as far to the left in its one half as it turns to the right in the other one, so it has the number $0$. With loops to the right one gets all negative numbers.
:::

Somebody irons your line. It may be moved and bent and stretched, and it may pass through itself. But at each moment it has to be a smooth closed line. And the place, the speed and the direction of the pencil must change without jumps if the time on the way and the moment of the ironing change together. In particular a small loop may not be pulled tight until it is gone. On a roundabout the direction makes a whole round. Also in a small loop that ends at a crossing the directions cannot all be nearly the same, for otherwise the pencil would only go forwards and could not come back to the crossing. So in the last moment the direction would jump.

:::try iron
Show: If one line can be ironed into another one, they have the same turning number. And if two smooth closed lines have the same turning number $k \ne 0$, one can be ironed into the other.
+++ A hint
The first half is short. For the second one, let both lines have the length $1$, and describe each of them by the direction $\theta(s)$ of the pencil after the way $s$.
+++ Another hint
Take directions between the two, $(1 - t)\,\theta_0(s) + t\,\theta_1(s)$. The line that is drawn with them need not close. By how much does it miss its beginning? Spread this mistake evenly over the whole line.
+++ Ours
*The same number is necessary.* While the line is ironed, its turning number changes without jumps, and it is whole. So it does not change.

*It is enough.* Enlarge or shrink both lines until they have the length $1$. This is ironing. Then change the timetable of the pencil until it moves with the speed $1$. Let $\gamma(u)$ be its place at the time $u$, with $0 \le u \le 1$, and $\sigma(u) = \int_0^u |\gamma'(v)|\,dv$ the way it has done. As $|\gamma'|$ is continuous and positive, $\sigma$ has an inverse $\tau$, and its derivative is continuous and positive too. For $0 \le t \le 1$ let the pencil be at $\gamma\left((1 - t)\,u + t\,\tau(u)\right)$ at the time $u$. In the brackets stands a function with a positive derivative, and this has the same value at both ends. So this is ironing as well, and for $t = 1$ the pencil has the speed $1$. Now the first line is given by a continuous angle $\theta_0(s)$ for $0 \le s \le 1$ with $\theta_0(1) = \theta_0(0) + 2\pi k$, and the second one in the same way by $\theta_1$. Write $e(\theta) = (\cos\theta, \sin\theta)$ for the arrow with the direction $\theta$. For $0 \le t \le 1$ let
$$\theta_t(s) = (1 - t)\,\theta_0(s) + t\,\theta_1(s), \qquad m_t = \int_0^1 e(\theta_t(s))\,ds .$$
A pencil with the velocity $e(\theta_t(s))$ would miss its beginning by $m_t$. So let it have the velocity $e(\theta_t(s)) - m_t$. Then it comes back. Its place after the time $s$ is
$$p_t + \int_0^s \left(e(\theta_t(u)) - m_t\right) du ,$$
where $p_t$ moves straight from the beginning of the first line to that of the second one. This depends without jumps on $s$ and $t$ together, and so does the velocity.

Does it ever stand still? The arrow $m_t$ is a mean of arrows of the length $1$. It is shorter than $1$, unless all these arrows are equal. But $\theta_t(1) = \theta_t(0) + 2\pi k$ with $k \ne 0$, so the arrows are not all equal. So $|m_t| < 1$, and the velocity is never $0$. It has the same value at the end as at the beginning, since $e(\theta_t(1)) = e(\theta_t(0))$. So at each moment $t$ we have a smooth closed line. For $t = 0$ and $t = 1$ there was no mistake, $m_t = 0$, and we have the two given lines.
:::

Hassler Whitney [published this in 1937](https://en.wikipedia.org/wiki/Regular_homotopy). [It also holds for the number $0$](A:top.intersections.whitney-graustein). Only there one has to avoid that at some moment all arrows are equal. Let both lines begin at a point where their angle is largest. Then at each moment the mean of the two angles, too, is largest at the beginning. It could be the same everywhere only if both angles were, and a line with a single direction never comes back. So *the turning number is all that a smooth line remembers* if it is ironed. The eight cannot become a ring. A ring that is run through to the left cannot become a ring that is run through to the right.

The same question can be asked for the surface of a ball. It may pass through itself, but it must not get a crease. Can it be turned inside out? In the plane the ring says no. In space Stephen Smale [showed in 1958](https://en.wikipedia.org/wiki/Sphere_eversion) that it can be done. His teacher first told him that this was obviously wrong.

:::try once
A smooth closed line does not cross itself and does not touch itself. Show that its turning number is $1$ or $-1$.
+++ A hint
Begin at the lowest point. Look at the direction from the place of the pencil at the time $s$ to its place at a later time $t$.
+++ Another hint
For $s = t$ take the direction of the pencil. The pairs $(s, t)$ with $0 \le s \le t \le 1$ form a triangle. Go from its corner $(0, 0)$ to its corner $(1, 1)$ on two different ways.
+++ Ours
Let $\gamma(s)$ be the place of the pencil at the time $s$, with $0 \le s \le 1$, and let $\gamma(0) = \gamma(1)$ be a lowest point of the line. There the pencil moves horizontally. Say that it moves to the right, otherwise look at the line in a mirror.

For $0 \le s < t \le 1$, except for $s = 0$, $t = 1$, let $D(s, t)$ be the direction from $\gamma(s)$ to $\gamma(t)$. As the line does not meet itself, these are two different points. For $s = t$ let $D(s, s)$ be the direction of the pencil, and for $s = 0$, $t = 1$ the opposite of the direction at the beginning. For if $s$ is a little more than $0$ and $t$ a little less than $1$, one looks from a place just after the lowest point back to a place just before it. As the line is smooth, $D$ has no jumps on the whole triangle.

Along the side $s = t$ the direction $D$ turns by the turning number. The other way from $(0, 0)$ to $(1, 1)$ leads over the corner $(0, 1)$. The triangle has no hole, so one way can be deformed into the other one, and $D$ turns by the same amount along both.

On the first part, from $(0, 0)$ to $(0, 1)$, one stands at the lowest point and looks at $\gamma(t)$. One never looks below the horizontal line. At first one looks to the right and at last to the left. So $D$ turns by half a round to the left. On the second part, from $(0, 1)$ to $(1, 1)$, one looks from $\gamma(s)$ to the lowest point, never above the horizontal line, at first to the left and at last to the right. This is again half a round to the left. Together it is one round.
:::

:::piece pairs
:::

*Here are the two ways through the triangle.* Each point of the triangle is a pair $(s, t)$. The arrow shows the direction from the earlier place to the later one. On the side $s = t$ it shows the direction of the pencil, and at the corner $(0, 1)$ the opposite of the direction at the beginning.

So if somebody drives round on a road that does not meet itself, the car has turned by exactly one round when it is back, however many bends to the left and to the right there are.

# The extra round
@ How often does a coin turn when it rolls round a coin?

Put two equal coins on the table. Hold the one, and let the other one roll once round it, without slipping. How often does it turn?

The rim that it rolls along is just as long as its own rim. So the answer seems to be *once*. Try it before you read on.

:::piece coin
:::

*Roll the coin once round.* The mark on it shows how it turns. Then change the size of the coin in the middle, and let the small coin also roll on the inside.

:::try coin
For two equal coins the picture says *twice*. The rim accounts for one round. Where does the other one come from? And how often does the coin turn if the one in the middle has three times the radius? Try to say it before you look.
+++ A hint
Sit in a small car that drives along the rim and always looks ahead. How does the coin turn as seen from the car? How does the car turn?
+++ Ours
Drive along the rim in a small car, always at the place where the coin touches. Seen from the car the coin turns on the spot, and its rim passes by. After the whole way the length of the large rim has passed by. This gives $\frac{2\pi R}{2\pi r} = \frac Rr$ rounds. But the car itself has turned once, for it has driven once round a ring. Seen from the table both add up, $\frac Rr + 1$. For equal coins this is $2$, and with three times the radius it is $4$.
:::

On 1 May 1982 an American admission test asked such a question. [The right answer was not among the choices](https://en.wikipedia.org/wiki/Coin_rotation_paradox). Three students proved this, and the test had to be graded anew.

:::try road
A coin with the radius $r$ rolls once along a smooth closed line of the length $L$ with the turning number $k$. The coin is so small that it touches the line only at one place at a time, and at a crossing it is lifted over the other passage. How often does it turn if it rolls on the right side of the line, and how often on the left side? What happens on an eight?
+++ A hint
The car drives along the line. In which sense does the coin turn as seen from the car, if it is on the right, and if it is on the left?
+++ Ours
The car looks ahead along the line, and it turns by $k$ rounds to the left, by the definition of the turning number. If the coin is on the right side and rolls forwards, it turns to the left as seen from the car, by $\frac L{2\pi r}$ rounds. So together there are
$$\frac L{2\pi r} + k$$
rounds to the left. On the left side of the line it turns to the right as seen from the car. So there are $\frac L{2\pi r} - k$ rounds to the right.

The outside of a ring that is run through to the left is its right side, and there one round is added. On the inside one round is lost. On an eight $k = 0$, and the coin turns as often as on a straight line of the same length.
:::

It does not matter how the line is bent. Only its length counts, and one whole number.

:::try days
A year has about $365\frac14$ days, counted from noon to noon. How often does the earth turn round itself in one year? How many days would a year have if the earth turned just as fast, but in the opposite sense? And the moon always shows us the same side. Does it turn?
+++ A hint
How many days would there be in a year if the earth did not turn at all?
+++ Ours
Choose a place that is not one of the poles. Think of the half plane that begins at the axis of the earth and contains the place. It is noon there when the sun passes through this half plane. We measure all directions against the distant stars, and we count parts of a turn too. The direction from the earth to the sun turns once in a year, in the same sense in which the earth itself turns. If the earth makes $T$ turns in a year, the half plane gains $T - 1$ turns on the sun. So $T - 1$ is about $365\frac14$, and the earth makes about $366\frac14$ turns. One turn is about four minutes shorter than a day.

If it turned in the opposite sense just as fast, the half plane and the sun would move towards each other. Together they would make $T + 1$ turns, so there would be about $367\frac14$ days.

The moon does turn, once on each way round the earth. If it did not turn, we would see all its sides one after the other, just as you see all sides of a person who walks round you and always looks to the north.
:::

:::try pair
Two equal coins lie on the table and touch each other. A third coin of the same size rolls once round both of them. How often does it turn?
+++ A hint
How does the way of the centre of a rolling coin depend on its turning?
+++ Another hint
On which arc round each of the two coins does the centre move?
+++ Ours
While a coin rolls on something that is at rest, the place where it touches is at rest for a moment, and the coin turns about this place. So its centre moves by $r$ times the angle by which it turns. *The number of rounds is the way of the centre, divided by $2\pi r$.* (For two equal coins the centre runs along a circle with the radius $2r$, and this gives $2$ again.)

Here the centre moves on two arcs, each with the radius $2r$, round the centre of one of the two coins. The arcs end where the third coin touches both. Then the three centres form a triangle with equal sides, so an angle of $60^\circ$ on each side of the middle line is missing. There remain $360^\circ - 120^\circ = 240^\circ$, that is two thirds of a circle, for each coin. So the coin turns
$$2 \cdot \frac23 \cdot \frac{2\pi \cdot 2r}{2\pi r} = \frac83$$
times. In the two dents nothing rolls. The third coin only changes the coin on which it rolls.
:::

# Out on the right, in on the left
@ How often must two lines meet?

In many old computer games whoever leaves the screen on the right comes in again on the left at the same height, and whoever leaves above comes in below. A closed line on such a screen need not look closed. It may consist of many strokes.

To see what it does, put copies of the screen side by side and one above the other, until they cover the whole plane. Now nobody has to jump. A walker who comes back to the same place of the screen comes to a copy of it that lies $p$ screens further to the right and $q$ screens further up. *These two whole numbers belong to the closed line.* Here too the line may pass through itself. If it is moved without jumps, the two numbers cannot change.

And nothing else is remembered. Let two closed lines have the same two numbers. Draw both in the large plane, and let each point of the one move straight to the corresponding point of the other. At each moment the end lies $p$ to the right of the beginning and $q$ above it, so on the screen the line is closed all the time.

:::piece field
:::

*Choose two numbers for each line, and count how often the lines meet.* Each mark counts as one meeting. If there is a number beside it, such as ×2, the lines meet so many times there, too close together for separate marks. Then bend the dark line. Can you make them meet less often?

:::try parallel
Two lines have the numbers $(3, 1)$ and $(1, 2)$ and are straight. How often do they meet? Find two lines that never meet, although neither of them can be pulled together to a point.
+++ A hint
Which numbers has a line that rests at a point?
+++ Ours
In the piece one counts $5$ meetings. For the second question take two lines with the same numbers, for example two level lines with $(1, 0)$ at different heights. A line that rests at a point has the numbers $(0, 0)$, and the numbers do not change when a line is moved. So neither of the two can be pulled together.
:::

:::try mustmeet
The bright line is straight and has the numbers $(r, s)$, which have no common factor. The dark line has the numbers $(p, q)$, and it may be as wild as it likes. We count the moments of one way round, and the end is not counted again, for it is the beginning. A straight line is run through with constant speed. Show that it is on the bright line at $|ps - qr|$ moments at least. Show that it is there at exactly so many moments if it is straight too and $ps \ne qr$.
+++ A hint
In the large plane the bright line has many copies. Find a function of $x$ and $y$ that is constant on each of them.
+++ Another hint
Take $h(x, y) = sx - ry$. Which values has $h$ on the copies of the bright line? How does $h$ change along the dark line?
+++ Ours
Let the screen have the sides $1$. In the large plane the bright line runs in the direction $(r, s)$, so $h(x, y) = sx - ry$ is constant along it, say $h = c$. If one moves it by $m$ to the right and by $n$ upwards, $h$ changes by $sm - rn$. This takes every whole number as a value. For let $d$ be the smallest positive value. Divide $r$ or $s$ by $d$. The remainder is a value too, and it is smaller than $d$, so it is $0$. So $d$ divides $r$ and $s$, and as these have no common factor, $d = 1$. The multiples of $1$ are all whole numbers. So the copies of the bright line consist of exactly those points at which $h - c$ is a whole number.

Now follow the dark line. At its end it is $p$ to the right of its beginning and $q$ above it, so $h$ has changed by $sp - rq = ps - qr$ in all. And $h$ changes without jumps. Say that this change is $D > 0$. Among the numbers from the first value of $h$ up to, but not including, the last one there are exactly $D$ that differ from $c$ by a whole number. The dark line takes each of them, at different moments. For $D < 0$ it is the same in the other direction, and for $D = 0$ there is nothing to show.

If the dark line is straight and $D \ne 0$, $h$ changes evenly. So it takes each value only once, and there are exactly $|D|$ such moments.
:::

So if $ps \ne qr$, the numbers force the lines to meet. If $ps = qr$, they leave it open. Two level lines at different heights never meet, and two at the same height meet at every moment. This is more than a computer game. If one glues the right side of the screen to its left side and the upper side to the lower one, one gets the surface of a ring, a *torus*.

:::try double
Show that a closed line on the screen with the numbers $(2, 0)$ must meet itself. You may use that an endless line in the plane that does not meet itself, and that repeats itself again and again on its way to the right, cuts the plane into a part above it and a part below it.
+++ A hint
In the large plane go on for ever. You get an endless line $G$ that repeats itself after each step of $2$ to the right. Move it by $1$.
+++ Another hint
Suppose that $G$ and the moved line $G'$ do not meet. Look at a highest and at a lowest point of $G'$.
+++ Ours
Suppose that the line does not meet itself. Draw it in the large plane, and go on for ever in both directions. This gives an endless line $G$ that becomes itself if it is moved by $2$ to the right, and it does not meet itself. Let $G'$ be the line $G$ moved by $1$ to the right. On the screen $G$ and $G'$ show the same line. A common point of $G$ and $G'$ would be a place that the closed line passes twice, at two different moments of one way round. So they do not meet.

As $G'$ is in one piece, it lies completely in the part above $G$ or completely in the part below $G$. But both lines reach up to the same height. Take a highest point of $G'$, and go straight up from it. One never meets $G$. So this point lies above $G$. In the same way both lines reach down to the same depth, and a lowest point of $G'$ lies below $G$. This is a contradiction.
:::

On the screen the order does not matter. Go first once to the right and then once upwards, or first upwards and then to the right. The two ways are the two halves of the rim of one screen, and one can be pushed over the screen into the other. So one may simply add the numbers.

:::answer 1
A number for each dot, a turning number, two numbers on the screen. **What does a closed line remember?** On what does it depend which of these numbers one gets?
:::

# Which nail first?
@ What if the order counts?

Back to the table. Drive two nails into it, so long that nobody can lift the line over them. The line may be pushed and stretched, and it may even pass through itself. Only the nails are in its way.

Each nail gives a number, how often the line goes round it. On the screen two numbers were enough. And with a single nail one number is enough. Describe two lines with the same number by the angle and the distance at which one sees the pencil from the nail, and take means of both. At each moment this gives a closed line that keeps off the nail. Are two numbers enough for two nails?

Let us call a line *caught* if it cannot be pulled together to its beginning without touching a nail, and otherwise *loose*. The beginning is held in its place.

From each nail draw a straight cut downwards to the edge of the table. The beginning lies on neither of them. Let the line consist of finitely many straight pieces, with no corner on a cut. Every other line can first be brought into this form. For it keeps some distance from the nails. Put corners on it, so close together that between two neighbours the line moves by less than half of this distance, move the corners off the cuts by still less, and let each point of the line go straight to the corresponding point of the new one. On the way no point meets a nail, and the beginning rests.

Follow the line from its beginning. If it crosses the cut of the left nail from left to right, write $a$. If it crosses from right to left, write $a^{-1}$. For the right nail write $b$ and $b^{-1}$. So each such line gets a *word*.

:::piece words
:::

*If you have drawn a line, it is here again, now between two nails.* Its word stands below it. Draw a line with the word $a\,b\,a^{-1}b^{-1}$. It goes round each of the nails $0$ times in all. Can it be pulled off?

If a letter and its reverse stand side by side, like $a\,a^{-1}$ or $b^{-1}b$, cross both out. Go on until this is no longer possible. Let us call what remains the *short word*.

:::try pull
Let nothing remain, so that the short word is empty. Show that the line can be pulled together to its beginning without touching a nail.
+++ A hint
Where is the line between two crossings that follow each other and belong to letters that one crosses out?
+++ Another hint
Take the table without the two cuts. From each of its points one can go straight up, away from the nails.
+++ Ours
Let the word contain $a\,a^{-1}$. After the crossing of the left cut from left to right the line stays off both cuts, until it crosses the left cut back again. So this piece runs on the table without the cuts, and it begins and ends just to the right of the same cut. On the table without the cuts everything can be pushed straight up, as far as one likes, without touching a nail. So push the piece up, except for its two ends, that are led straight up too. High above there are no cuts and no nails, and there the piece can be replaced by a straight one. So the whole piece can be exchanged for any other one with the same ends off the cuts, for example for a short one that runs along the cut. Now push it over the cut. Both crossings are gone.

Do this again and again, until the word is empty. Then the line never crosses a cut, and in the same way it can be pulled together to its beginning.
:::

And if something remains? Then we have to show that *nobody* will ever pull the line off, however skilful they are. For this we need a witness.

:::law Cards as witnesses
Put some cards in a row. Choose a shuffle for the letter $a$ and another one for the letter $b$, and for $a^{-1}$ and $b^{-1}$ take the shuffles that undo them. Do the shuffles of a word one after the other. If a line is moved without touching a nail, and without moving its beginning, the shuffles of its word still bring the cards into the same order as before.
:::

The reason is short, if we work with lines that have finitely many corners. We take from topology that each deformation can then be replaced by small steps. In each step one side of a small triangle is replaced by the two other ones, or the reverse, and no nail lies in the triangle. The triangles can be taken so small that each meets at most one cut, and no corner lies on a cut. A cut that enters the triangle also leaves it. If it leaves through one of the two other sides, the letter stays. If it enters through the one of them and leaves through the other, a letter and its reverse are written or crossed out, one after the other. So the word only changes by such pairs, and to do a shuffle and undo it does nothing to the cards.

A line that rests at its beginning has the empty word, and it moves no card. So if a word moves a card, for some choice of the two shuffles, its line is caught.

:::try cards
Take any short word that is not empty, with $n$ letters. Put $n + 1$ cards in a row. Find a shuffle for $a$ and one for $b$ such that the word carries the first card to the last place.
+++ A hint
Let the first letter carry the card from the place $0$ to the place $1$, the second one from $1$ to $2$, and so on. What does this demand from the two shuffles?
+++ Another hint
Could there be two demands that contradict each other? Look at neighbouring letters.
+++ Ours
Number the places from $0$ to $n$. The letter number $i$ has to carry a card from the place $i - 1$ to the place $i$. If this letter is $a$, the shuffle for $a$ has to carry $i - 1$ to $i$. If it is $a^{-1}$, the shuffle for $a$ has to carry $i$ to $i - 1$. For $b$ it is the same.

*No two demands contradict each other.* The shuffle for $a$ would have to carry the place $i$ to two different places only if it is to carry $i$ to $i + 1$ and also $i$ to $i - 1$. Then the letter number $i$ is $a^{-1}$ and the letter number $i + 1$ is $a$. These would have been crossed out. Two different places would have to go to the same place $i$ only if the letter number $i$ is $a$ and the letter number $i + 1$ is $a^{-1}$. These too would have been crossed out.

So the shuffle for $a$ is fixed for some places, and it carries different places to different ones. As many places are free at the start as at the goal. Fill them in any way. Do the same for $b$. Then the word carries the card from $0$ to $1$, from $1$ to $2$, and at last to $n$.
:::

So each word has a pack of cards made to measure. No single pack is enough for all words. For $n$ cards the word in which $a$ stands $n!$ times does nothing, whatever shuffle one takes for $a$. For if one repeats the shuffle, each card is back for the first time after at least $1$ and at most $n$ steps, and this number divides $n!$.

:::piece cards
:::

*Write a short word, and do its letters one after the other.* The strong bows show what the letters demand from the two shuffles. The thin broken bows fill the free places.

:::law What a line between two nails remembers
A closed line with a fixed beginning can be pulled together to its beginning exactly if its short word is empty.
:::

The word tells even more. Let two lines have the same beginning. Run through the first one, and then backwards through the second one. This line is loose exactly if the first can be moved into the second. For a way that is run through backwards and then forwards can be drawn back. So one may put the second line, backwards and forwards, behind the first one, and then the loose part shrinks away. If both have the same short word, everything can be crossed out. If their short words are different, cross out what is equal at their ends. Something remains, and it is short, so the line is caught. So *two lines with the same beginning can be moved into each other, with this beginning held, exactly if they have the same short word*. For one and the same line it follows that the order of crossing out does not matter.

So this line remembers more than numbers. It remembers a story, first left round the one nail, then right round the other one, and the order counts.

:::read R:dev.top.turns.two-nails.picture-on-two-nails | Does it matter which loop comes first?
Another witness for the word $a\,b\,a^{-1}b^{-1}$: three roots of an equation that change places.
:::

:::try again
Show: If a line between the two nails is caught, it stays caught if one runs through it twice, or three times.
+++ A hint
Try the word $a\,b\,a^{-1}$. What happens when it is written twice?
+++ Ours
Let $w$ be the short word of the line, not empty. Written twice, letters may be crossed out in the middle, if the last letter of $w$ is the reverse of the first one. Take such letters off both ends as often as possible. Then $w = u\,v\,u^{-1}$, where $u^{-1}$ is the word $u$ backwards with all letters reversed. The word $v$ is not empty, for otherwise $w = u\,u^{-1}$ could be crossed out. And the last letter of $v$ is not the reverse of its first one.

Written twice, $w$ becomes $u\,v\,u^{-1}u\,v\,u^{-1}$. In the middle $u^{-1}u$ is crossed out, and $u\,v\,v\,u^{-1}$ remains. Here nothing more can be crossed out: not inside $w$, for it was short, and not where $v$ meets $v$. So it is a short word that is not empty. For three times and more it is the same.
:::

:::try begin
Now nobody holds the beginning any more. It may be moved like all other points of the line. Show that the lines with the words $a\,b$ and $b\,a$ can be deformed into each other. Show nevertheless that a line that was caught before is still caught.
+++ A hint
For the first half, choose another point of the same line as its beginning.
+++ Another hint
Suppose that the line shrinks to a point while its beginning runs along a way. How can one do the same with the beginning held?
+++ Ours
Let the beginning slide along the line itself, over the crossing that belongs to $a$. The line on the table is still the same, but now one reads $b$ first and $a$ last. The new beginning is at another place. So lead it to the beginning of the second line, on a way that runs high above the nails and crosses no cut: at each moment go first along the part of the way that is done, backwards, then once round the line, and then along this part again. This adds no letter. Now both lines have the same beginning and the word $b\,a$. So the one can be moved into the other.

For the second half, suppose that the line shrinks to a point while its beginning runs along a way $c$. At each moment take the following line: go from the old beginning along $c$ to the place where the beginning is now, once round the line as it is now, and back along $c$. All these lines begin at the old place. The first one is the given line. The last one goes along $c$, rests, and goes back, and it can be drawn back along $c$ to the beginning. So the line could have been pulled together with its beginning held. It was not caught.
:::

Count two lines with the same beginning as equal if one can be moved into the other while the beginning is held. They can be run through one after the other, and one can calculate with them as with words. This is the *fundamental group* of the table with two nails.

:::read R:dev.top.loops.group.forget-the-timetable | Why do loops form a group?
What has to be forgotten so that going back undoes going forth.
:::

Elsewhere a line can be caught, and loose when it is run through twice. A plate on your hand can be turned round twice until your arm is free again, though it is twisted after one round.

:::read R:dev.top.sheets.rotations.belt | Where do coverings come from?
Among the rotations of space there is a closed way that is caught, and run through twice it is loose.
:::

# The line is the nail
@ Can a knot be proved?

Until now the line was allowed to pass through itself. Take a real rope, tie a knot into it, and join its two ends. If the rope could pass through itself, one could lay it flat as a ring, for in space there are no nails. But it cannot. *The rope is in its own way.*

Draw its shadow on the table. At each crossing leave a gap in the line that runs below. So the picture falls into *arcs*. Each arc runs from one gap to the next one. We assume that the rope can be laid with finitely many straight pieces, and that its shadow has only finitely many crossings. In each of them just two passages meet, and they cross and do not only touch.

:::piece knot
:::

*Touch an arc to change its colour.* At each crossing two pieces of the rope cross. Look at three colours there: that of the piece above, and those at the two ends of the gap below it. The rule: *at each crossing these are either three equal colours or three different ones.* With a single colour this always works. On which of the three ropes can you use more than one colour?

Now the rope is pulled about. What is allowed? It is not enough that the rope never meets itself. For one could pull a knot in it tighter and tighter, until it shrinks to a point and is gone. At each moment before the end the knot would sit on a short piece of the rope, and this piece would get shorter and shorter until nothing is left of it. The rope would never meet itself, and it would never jump. So let all the space round the rope move along with it. At the beginning everything is in its place. At each moment the whole space is carried to itself, so that different points stay different, without jumps, and also without jumps on the way back. And all this changes with the time without jumps. If this is so, we say that the rope is *moved*.

The shadow changes all the time. But one can also come from the first shadow to the last one by deforming the picture on the table and by finitely many steps of three kinds. A small loop is made or straightened. A piece is pushed over another one, or drawn back. A piece is pushed across a crossing, above it, below it, or between its two lines.

:::piece shadows
:::

*Go slowly through each of the three moves.* Here the paint only tells the pieces apart. It is not yet a colouring by the rule.

That these three moves are enough goes back to [James Alexander and Garland Briggs in 1926 and by Kurt Reidemeister in 1927](https://en.wikipedia.org/wiki/Reidemeister_move). We take it from them.

:::try moves
Give the colours the numbers $0$, $1$ and $2$. Show first that the rule says: if $x$ is the colour above and $y$ and $z$ are the colours below, then $y + z$ and $2x$ leave the same remainder on division by $3$. Then show that *the number of colourings does not change* under the three moves.
+++ A hint
So the arc above and one of the arcs below determine the other one, $z = 2x - y$.
+++ Another hint
In each move the colours of the ends that lead out of the picture must stay the same. For the third move, let the uppermost piece have the colour $x$, the middle one $y$ and the lowest one $z$. In which two orders can the lowest one run below the others?
+++ Ours
*The rule.* If the three colours are equal, then $y + z = 2x$. If they are different, then $x + y + z = 0 + 1 + 2 = 3$, so $y + z = 3 - x$, and this leaves the same remainder as $2x$. If exactly two of the three are equal, the rule does not hold: for $y = z \ne x$ the number $2y - 2x$ is not divisible by $3$, and for $y = x \ne z$ the number $z - x$ is not.

Now we calculate with remainders on division by $3$.

*A small loop.* It has one crossing. There the arc above is also one of the two arcs below. So $x + z = 2x$, and $z = x$. The loop has only one colour, the one that was there before.

*A piece $x$ is pushed over a piece $y$.* Between the two crossings $y$ gets a new colour $2x - y$. At the second crossing it becomes $2x - (2x - y) = y$ again. So outside nothing changes, and inside there is just one possibility.

*Across a crossing.* Let the uppermost piece have the colour $x$. The middle one has the colour $y$ on the one side of it and $2x - y$ on the other. The lowest one comes with the colour $z$. If it first runs below the middle piece, where this has the colour $y$, and then below the uppermost one, it becomes $2y - z$ and then $2x - 2y + z$. If it first runs below the uppermost piece and then below the middle one, where this has the colour $2x - y$, it becomes $2x - z$ and then $2(2x - y) - (2x - z) = 2x - 2y + z$. This is the same. So outside nothing changes, and the colours inside are determined.

In all cases each colouring before the move belongs to exactly one colouring after it.
:::

:::try trefoil
The first rope has three crossings and three arcs. At each crossing all three arcs meet. Count its colourings with three colours, those with one colour included. Why can nobody untie it?
+++ Ours
Choose the colours of two arcs freely. This gives $9$ possibilities. The rule at one crossing determines the third colour. At the two other crossings the same three arcs meet, and "all equal or all different" does not ask which arc is above. So the rule holds there too, and there are $9$ colourings.

A ring without a crossing has one arc, so it has $3$ colourings. The number does not change if the rope is moved. As $9 \ne 3$, the rope never becomes a ring. *Three colours are the proof.*
:::

:::try chain
Are there infinitely many different knots? Tie the first knot $n$ times into the same rope, one after the other, and join the ends only then. Count the colourings with three colours.
+++ A hint
Look at one knot in a rope whose ends are still free. Cut one arc of the first picture, and call the colours of the two ends $x$ and $x'$. Must they be equal?
+++ Ours
Cut one arc of the first picture, near one of its ends. Now there are two arcs with the colours $y$ and $z$, and two pieces with free ends, with the colours $x$ and $x'$. The rules at the three crossings are
$$x + z = 2y, \qquad y + z = 2x, \qquad x' + y = 2z .$$
The first one gives $x = 2y - z$, and the last one $x' = 2z - y$. Their difference is $3y - 3z$, so with remainders on division by $3$ *both ends have the same colour*. The second rule then holds by itself, for $2x - y - z = 3y - 3z$ too. So for each colour $x$ of the end one may choose $y$ freely, and all the rest is determined. These are $3$ possibilities.

Now the knots follow each other in one rope. The end of each one is the beginning of the next one, so one colour runs through all of them. Choose it, and then choose freely in each knot. This gives $3 \cdot 3^n$ colourings. For $n = 0, 1, 2, 3, \dots$ these numbers are all different. So no two of these ropes can be moved into each other, and there are infinitely many knots.
:::

These colours are old friends. Stand above the table, let a thread down, lead it below one arc and up again to you. This is a closed line in the space round the rope, and the rope is the nail. If the arc has the colour $x$, let the thread shuffle three cards: the card number $x$ stays, and the two others change places. In numbers, the card $c$ goes to the place $2x - c$.

:::try threads
At a crossing let the arc above have the colour $x$ and the two arcs below the colours $y$ and $z$. If one pulls the thread round $z$ across the crossing, it becomes a thread that goes round $x$, then round $y$, and then round $x$ in the opposite sense. Show that both do the same to the cards. Does the order count for two threads round arcs with different colours?
+++ A hint
Do $c \mapsto 2x - c$, then $c \mapsto 2y - c$, and then the first one again.
+++ Ours
The shuffle for $x$ undoes itself. So for the cards it does not matter in which sense a thread goes round $x$. The card $c$ goes to $2x - c$, then to $2y - 2x + c$, and then to $2x - (2y - 2x + c) = 2(2x - y) - c$. By the rule of the colours $z$ and $2x - y$ leave the same remainder. So this is $2z - c$, just as for the thread round $z$.

First $x$ and then $y$ carries $c$ to $c + 2(y - x)$. First $y$ and then $x$ carries $c$ to $c - 2(y - x)$. The two places differ by $4(y - x)$, and this is not divisible by $3$ if $x$ and $y$ are different. So the order counts.
:::

One crossing is not yet a proof about all deformations of a thread. For this we take a theorem of Wilhelm Wirtinger from topology. Let all threads have the same fixed beginning above the picture. Choose a direction in which one runs along the rope. For each arc take a thread that first goes high above the picture to a place on the right of this arc, away from the crossings. There it goes straight down, just below the arc to its left side, and straight up again, so near to the arc that it goes below no other one. High above the picture it returns to the beginning. Each arc gets a letter of its own for its thread, also if two arcs have the same colour. Then each closed thread can be put together from these threads, run through forwards or backwards. And all equalities between such products follow from those at the crossings. If $x$ is the thread of the arc above and $y$ and $z$ are those of the arcs below, then $z$ equals $x\,y\,x^{-1}$ or $x^{-1}y\,x$, depending on the directions at this crossing. Our shuffles undo themselves, so the calculation holds for both. So every thread has a shuffle that no deformation changes.

So once more *the witness consists of three cards*. If at least two colours are used in a colouring, there are two threads for which the order counts. In the space round a plain ring the order never counts, for there every thread is made of a single one and its reverse.

The number of colourings can also be used with [any number $n \ge 2$ of colours](A:top.knots.colouring). Then the rule is that $y + z$ and $2x$ leave the same remainder on division by $n$. What we have just said about the order was shown for three colours only.

:::answer 2
Words between nails, colours on a rope. **What does a closed line remember?** What did you need each time to prove that something is not forgotten?
:::

# What no witness can tell
@ Is there a method that finds out of every line whether it is loose?

On the surface of a ball every closed line can be pulled together to a point. Such a surface does not catch anything, and yet it is not nothing. So closed lines do not see everything.

:::read R:dev.top.loops.sphere.touch-everything | Does a loop remember anything on a sphere?
Why this is so, even for a line that runs through every point of the surface.
:::

But sometimes they see enough. In 1904 Henri Poincaré asked about spaces that look near each of their points like the space in which we live, so that they have no rim. They are not empty, they are compact and in one piece, and any two of their points have neighbourhoods that do not meet. Suppose that in such a space every closed line can be pulled together. Is it then homeomorphic to the three-dimensional *sphere*, the rim of a ball in four dimensions? In 2002 and 2003 Grigori Perelman [put papers on the net](https://en.wikipedia.org/wiki/Poincar%C3%A9_conjecture) that prove it. He declined the prize of a million dollars.

## Spaces with rules

Between the nails there was one rule only: what stands beside its reverse may be crossed out. One can build spaces with further rules. Bend a wire into some rings that all begin at the same point, one ring for each letter. As between the nails, a finite word in these letters describes a closed line that begins there. Now sew in a skin. Take a disc, and lead its rim along the rings, for example three times round the ring $a$. Then the line $a\,a\,a$ can be pulled together over the skin. For each rule one sews in one disc.

We take a theorem about such spaces from topology. Every closed line that begins at the common point can be deformed until it runs only along the rings and has a finite word, also if it ran through the discs before. In all that follows the beginning is held at the common point. Then two words belong to lines that can be deformed into each other exactly if one word becomes the other one by finitely many steps. In particular a closed line can be pulled together exactly if its word can be made empty in the following way: one may cross out or write in a letter with its reverse, and one may also cross out or write in, at any place, the rim of a disc, forwards or backwards.

:::try thirds
There is one letter $a$ and the rule $a\,a\,a = \text{nothing}$. How many closed lines are there, if two lines count as the same when one can be deformed into the other with the beginning held? Prove that $a$ itself is caught.
+++ A hint
Look for a witness.
+++ Ours
Each word is nothing but a number of rounds, and three rounds may be left out or added. So at most the words nothing, $a$ and $a\,a$ are different. As a witness take a wheel that turns by a third of a round for each $a$, and back for each $a^{-1}$. To cross out $a\,a\,a$, or to write it in, does not change the position of the wheel. The same is true for $a\,a^{-1}$. The three words leave the wheel in three different positions. So there are exactly three closed lines, and $a$ is caught.
:::

:::try vanish
There are two letters and two rules:
$$a\,b\,a^{-1} = b\,b, \qquad b\,a\,b^{-1} = a\,a .$$
(The rims of the discs are $a\,b\,a^{-1}b^{-1}b^{-1}$ and $b\,a\,b^{-1}a^{-1}a^{-1}$.) Show that every closed line can be pulled together.
+++ A hint
Look at the word $a\,b\,a^{-1}b^{-1}$, and calculate it in two ways.
+++ Ours
From the first rule, $a\,b\,a^{-1}b^{-1} = b\,b\,b^{-1} = b$. The second rule, read backwards with reversed letters, is $b\,a^{-1}b^{-1} = a^{-1}a^{-1}$. So $a\,b\,a^{-1}b^{-1} = a\,a^{-1}a^{-1} = a^{-1}$. Together $b = a^{-1}$. Put this into the first rule: $a\,b\,a^{-1}$ becomes $a\,a^{-1}a^{-1} = a^{-1} = b$. So $b = b\,b$, and thus $b$ is nothing. Then $a = b^{-1}$ is nothing too. All words are empty.
:::

Nobody would see this at a glance. The rules look harmless, and they pull everything together. With other rules it may take thousands of steps until a word is empty, and as long as one has not succeeded, one does not know whether one should go on or look for a witness.

:::law No procedure for all words
There is a list of finitely many letters and finitely many rules such that no computer program can decide, for each word, whether it can be made empty.
:::

Pyotr Novikov [proved this](A:grp.undecidable.novikov-boone) [in 1955, and William Boone in another way in 1958](https://en.wikipedia.org/wiki/Word_problem_for_groups). The list can be built of wire and skin, though perhaps not in a space with only three dimensions. So there is a space, made of finitely many rings and discs, in which the question "is the line with this word loose?" has an answer each time, but no method finds it each time. If a line is loose, one finds it out some day, by trying all steps in a row. What no method can find for every line is that it is caught.

A single line may still be decided, by a proof or by a witness. And for some spaces there is a method for all lines, for example for the table with two nails, if the line is given by its finitely many corners: move the corners off the cuts as before, write down the word and shorten it. For a closed rope there is another question. It is not whether the rope can be pulled together as a line that may pass through itself, for in space this is always possible. It is whether the rope can be moved into a plain ring. Wolfgang Haken found [a procedure](https://en.wikipedia.org/wiki/Unknotting_problem) that decides this for every shadow with finitely many crossings.

# Your turn
@ What has not been forgotten?

## Four problems

:::try star
**Stars.** A star has $p$ straight sides. Whoever walks round it turns to the left at each of the $p$ tips, each time by less than half a round, and has made $q$ rounds in all when they come back. What is the sum of the angles in the $p$ tips? The star need not be regular.
+++ A hint
Whoever comes to a tip with the angle $\alpha$ turns by $180^\circ - \alpha$.
+++ Ours
At a tip with the angle $\alpha$ one turns by $180^\circ - \alpha$. Together this is $q \cdot 360^\circ$. So
$$p \cdot 180^\circ - (\text{sum of the angles}) = q \cdot 360^\circ ,$$
and the sum of the angles is $(p - 2q) \cdot 180^\circ$. For $q = 1$ this is the known sum of the angles in a polygon that bends only to the left. Join every second corner of a regular pentagon. This gives the star with five tips and five turns of $144^\circ$, so $q = 2$, and the sum is $180^\circ$, as in a triangle. It stays the same if the star is distorted without jumps, as long as each turn to the left stays between $0^\circ$ and $180^\circ$. For then the whole number $q$ cannot jump. A star with seven tips may have $q = 2$ or $q = 3$, with the sums $540^\circ$ and $180^\circ$.
:::

:::try parity
**Crossings.** A smooth closed line crosses itself $d$ times, each time with two passages that cross at an angle, so that their directions are neither equal nor opposite. It meets itself nowhere else, and never three times at one place. Show that its turning number and $d$ cannot both be even, and not both odd.
+++ A hint
Exchange the ways out at each crossing, as you did for the dots.
+++ Another hint
What happens to the turning of the direction if one rounds off the two new corners? How often do the lines turn that remain at the end?
+++ Ours
First make the two pieces at each crossing straight close to the crossing. This can be done by a little ironing in a small disc that contains nothing else of the line, so $k$ and $d$ stay the same.

The pencil runs through a crossing once in a direction $u$ and once in a direction $v$. Exchange the ways out. At the one new corner the direction changes from $u$ to $v$, at the other one from $v$ to $u$. Round off both corners. The two turns are equally large, less than half a round, and they go to opposite sides. So together they are $0$, and the sum of the turning numbers of all lines is still the old turning number $k$.

Each time the number of closed lines changes by exactly $1$. If the two passages belong to one line, it falls into two. If they belong to two lines, these become one. At the beginning there is one line. So after $d$ exchanges the number of lines is even if $d$ is odd, and odd if $d$ is even. None of these lines crosses itself or touches itself, so each of them has the turning number $1$ or $-1$. So $k$ is a sum of as many numbers $\pm1$ as there are lines, and it is odd exactly if this number of lines is odd. So $k$ is odd exactly if $d$ is even.

For the ring $k = 1$ and $d = 0$, for the eight $k = 0$ and $d = 1$. Does it hold for your own line?
:::

:::try five
**Four crossings.** The third rope has four arcs $A$, $B$, $C$, $D$ and four crossings. At the first one $A$ runs above $B$ and $C$, at the second one $D$ above $A$ and $B$, at the third one $B$ above $C$ and $D$, and at the fourth one $C$ above $D$ and $A$. Show that with three colours only a single colour works. Show nevertheless that nobody can untie the rope.
+++ A hint
In "three equal colours or three different ones" the number $3$ is hidden. Write the rule as $y + z = 2x$, and look again at the proof for the three moves.
+++ Another hint
Take the numbers $0, 1, 2, 3, 4$ and remainders on division by $5$.
+++ Ours
Write the colours as numbers. The four rules are
$$B + C = 2A, \quad A + B = 2D, \quad C + D = 2B, \quad D + A = 2C .$$
The first one gives $C = 2A - B$, and the third one $D = 2B - C = 3B - 2A$. Put this into the second one: $A + B = 6B - 4A$, that is $5A = 5B$. The fourth one gives $3B - A = 4A - 2B$, and this is again $5A = 5B$.

*Remainders on division by $3$.* There $5A = 5B$ means $A = B$, and then all four colours are equal.

*Remainders on division by $5$.* There $5A = 5B$ is always true. So $A$ and $B$ can be chosen freely, and there are $25$ colourings, for example $A = 0$, $B = 1$, $C = 4$, $D = 3$. The proof for the three moves only used $y + z = 2x$ and calculations that hold for all remainders. In the first move $x + z = 2x$ gives $z = x$. So the number of these colourings does not change either. A ring has $5$. So the rope is knotted, and it is also no deformation of the first one, which has only $5$ of these colourings: there $x + y = 2z$ and $y + z = 2x$ give $3x = 3z$, so $x = z$ and then $y = x$.
:::

:::try fourletters
**Four letters and all cards of the world.** There are four letters and the rules
$$a\,b\,a^{-1} = b\,b, \quad b\,c\,b^{-1} = c\,c, \quad c\,d\,c^{-1} = d\,d, \quad d\,a\,d^{-1} = a\,a .$$
Somebody looks for four shuffles of finitely many cards that obey these rules, as witnesses. Show that only the four shuffles that do nothing obey them.
+++ A hint
If one repeats a shuffle of finitely many cards often enough, everything is as before. Let $n_a \ge 1$ be the least number of repetitions, at least one, after which the shuffle $a$ has done nothing. What do the rules say about $n_a$ and $n_b$?
+++ Another hint
Show that $n_b$ divides $2^{n_a} - 1$. Then look at the smallest prime number that divides one of the four numbers.
+++ Ours
From $a\,b\,a^{-1} = b^2$ one gets $a\,b^m a^{-1} = b^{2m}$, and so, step by step, $a^k\,b\,a^{-k} = b^{2^k}$. For $k = n_a$ the shuffle $a^k$ does nothing. So $b = b^{2^{n_a}}$, and $2^{n_a} - 1$ repetitions of $b$ do nothing. If $m$ repetitions of $b$ do nothing, $n_b$ divides $m$: divide $m$ by $n_b$. The remainder is smaller than $n_b$, and so many repetitions do nothing too, so it is $0$. So $n_b$ divides $2^{n_a} - 1$. In the same way $n_c$ divides $2^{n_b} - 1$, $n_d$ divides $2^{n_c} - 1$, and $n_a$ divides $2^{n_d} - 1$.

Suppose that not all four numbers are $1$. Let $\ell$ be the smallest prime number that divides one of them. As the rules go round in a ring, we may say that it divides $n_b$. Then $\ell$ divides $2^{n_a} - 1$. So $\ell$ is odd. Let $e$ be the least positive number for which $\ell$ divides $2^e - 1$. Then $e$ divides $n_a$, by the same division with remainder, and $e$ is larger than $1$, since $\ell$ does not divide $2^1 - 1 = 1$. And $e \le \ell - 1$, since $\ell$ divides $2^{\ell - 1} - 1$, by Fermat. So $e$ has a prime factor that is smaller than $\ell$, and it divides $n_a$. But $\ell$ was the smallest one. This is a contradiction.
:::

Graham Higman [invented these rules in 1951](https://en.wikipedia.org/wiki/Higman_group). With them the letters are *not* nothing, for he proved that [infinitely many different words remain](A:grp.trees.higman). So in the space with four rings and four discs there are lines that are caught, and no finite pack of cards will ever bear witness to it.

## Still open

*The tangled rope.* There is a procedure that tells whether a rope can be untied. Is there a quick one, whose time grows only like a power of the number of crossings? [This is not known](https://en.wikipedia.org/wiki/Unknotting_problem). In 2021 Marc Lackenby announced a procedure that is nearly as quick.

*Rules that hide well.* Take two letters and the rules $a\,a\,a = b\,b\,b\,b$ and $a\,b\,a = b\,a\,b$. Both letters are nothing. For the second rule gives $(a\,b)\,a\,(a\,b)^{-1} = b\,a\,b\,b^{-1}a^{-1} = b$, and so $(a\,b)\,a^3\,(a\,b)^{-1} = b^3$. But $a^3 = b^4$ may change places with $a$ and with $b$, so the left side is $a^3$. So $b^3 = a^3 = b^4$, and $b$ is nothing. Then $a$ is nothing too, for $b = (a\,b)\,a\,(a\,b)^{-1}$. Write each rule as the rim of its disc, $a\,a\,a\,b^{-1}b^{-1}b^{-1}b^{-1}$ and $a\,b\,a\,b^{-1}a^{-1}b^{-1}$. But can one also change these two words, step by step, into the words $a$ and $b$? The allowed steps are: write one of the words backwards with all letters reversed, put a letter before it and its reverse behind it, write the other word behind it, or cross out or write in a letter beside its reverse. James Andrews and Morton Curtis [supposed in 1965](https://en.wikipedia.org/wiki/Andrews%E2%80%93Curtis_conjecture) that for as many rules as letters this always works if all letters are nothing. For these two words nobody has found the steps. If one may add further letters together with the rules that they are nothing, then the steps can be found, as a preprint of 2024 reports. [A preprint of January 2025](https://arxiv.org/abs/2501.18601) writes such steps out, found with the help of a computer.

:::found
- Each region of a closed line has a whole number, and at each step over a place that the pencil passes only once it changes by one
- A line of straight pieces alone knows the area, counted with these numbers
- Two smooth lines can be ironed into each other exactly if they have the same turning number, and for a line that does not meet itself it is $1$ or $-1$
- A small coin that rolls along a smooth closed line with the turning number $k$ makes $k$ rounds more than on a straight line if it rolls on the right side, and $k$ fewer on the left side
- On a screen without edges two whole numbers are remembered, and they can force two lines to meet
- Between two nails a line whose beginning is held fast remembers a short word, and a row of cards can prove that two such words are different
- Three colours prove that the simplest knot is a knot, and that there are infinitely many different knots. They do not show every knot: for the third rope it took five colours
- There are spaces in which no procedure tells which lines are loose
:::

:::answer 3
**What does a closed line remember?** Read your earlier answers. What do you say now, and how would you prove to somebody that a line has not forgotten something?
:::

:::ours
A closed line that may be moved remembers what no permitted move can change. So the answer depends on what is permitted. If it only has to keep off one point, it remembers one whole number. If it has to stay smooth on the table, and its direction changes without jumps along the line and during the move together, it remembers how often its direction has turned. On a screen without edges it remembers two numbers, and between two nails, with its beginning held, a whole short word in which the order counts. A rope that is moved together with all the space round it remembers, among other things, how often it can be coloured.

To know completely what is remembered one needs two proofs that go in opposite directions. The one shows how lines with the same memory can be moved into each other, by taking means, by pulling up or by crossing out. The other one shows that lines with different memories cannot be moved into each other, and for this one needs a witness that no move can deceive, such as a whole number or a shuffle of cards. For the ropes the colours are only a witness, and two different knots may have equally many.

It is not always possible to read the memory. For the table with nails there is a method that always comes to an end, if the line consists of straight pieces and is given by the finite list of its corners. There are other spaces for which no method can decide of every line whether it is loose, although for each single line only one of the two is true.
:::
