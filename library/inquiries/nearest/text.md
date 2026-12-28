title: The smallest correction
question: What does one do when nothing fits?
design: nearest
needs: vectors as lists of numbers, linear combinations, dimension; integrals of powers in the fifth chapter
colour: #4d5a8c
form: chapters

# Round the hill
@ Who is right when three measurements contradict each other?

Three people walk round a hill, each a third of the way, and measure how much higher or lower they are at the end. The first says: $20$ metres up. The second: $13$ up. The third: $30$ down. Now they are back where they began, and by their numbers they are $3$ metres higher than before.

That is impossible. Somebody is wrong, or all are, and nobody knows who. Still they need heights for their map. So the numbers have to be corrected, and one wants to correct as little as possible.

:::try three
Corrected numbers must add up to $0$. Which correction would you choose? Suppose that you measure its size by adding the squares of the three changes. Which is then the smallest?
+++ A hint
The three changes have the sum $-3$. Write them as $-1 + a$, $-1 + b$, $-1 + c$.
+++ Ours
Everybody loses one metre: $19$ up, $12$ up, $31$ down. With changes $-1 + a$, $-1 + b$, $-1 + c$ we have $a + b + c = 0$, and the sum of the squares is
$$3 - 2(a + b + c) + a^2 + b^2 + c^2 = 3 + a^2 + b^2 + c^2 .$$
So it is smallest for $a = b = c = 0$, and only then.
:::

One could measure the size in another way, and we shall come back to that. Squares have something in their favour already now: they punish one large change more than several small ones, and they do not prefer anybody.

With more ways it is no longer clear what to do. On the next hill there are four places and five ways, and the ways form two rounds that share a side.

:::piece loop
:::

*The number at each way is the measured one, in the direction of the arrow.* Set the heights of $A$, $B$ and $C$ over $S$. In red you see by how much each measured number is too large. Make the sum of the squares as small as you can.

:::try balance
Look at the best heights that you can find. At each place compare the red numbers on the ways that lead *to* it with those on the ways that lead *away*. Why must it be so?
+++ A hint
Suppose that all is as good as possible. Now lift the place $A$ by a small amount $h$. What happens to the red numbers?
+++ Ours
At the best heights $A = 31$, $B = 54$, $C = 40$, the red numbers that lead to a place have the same sum as those that lead away. At $B$, for example, $2$ and $-3$ arrive and $-1$ leaves.

If one lifts a place by $h$, the red numbers on the ways that lead to it become smaller by $h$, and those on the ways that lead away become larger by $h$. Let $I$ be the sum of the red numbers that arrive, $O$ of those that leave, and $k$ the number of ways at the place. The sum of the squares changes by
$$-2h\,I + 2h\,O + k h^2 = 2h\,(O - I) + kh^2 .$$
If $O$ were not equal to $I$, one could choose a small $h$ with the right sign, and this would be negative. So at the best heights $O = I$.
:::

What arrives leaves again. The mistakes behave like water in pipes that nobody has made a hole in. We did not put that in. We only asked for the smallest correction.

:::try solve
Use this to calculate the best heights without trying.
+++ Ours
Let $a$, $b$, $c$ be the heights. The red numbers are $33 - a$ on the way to $A$, $25 - (b - a)$ from $A$ to $B$, $51 - b$ from $S$ to $B$, $-15 - (c - b)$ from $B$ to $C$ and $-41 + c$ from $C$ to $S$. The balance at $A$, $B$ and $C$ says
$$2a - b = 8, \qquad 3b - a - c = 91, \qquad 2c - b = 26 .$$
From the first and the third, $a = \frac{b + 8}2$ and $c = \frac{b + 26}2$. In the second one gets $2b - 17 = 91$, so $b = 54$, $a = 31$, $c = 40$.
:::

We know now that the best heights must be balanced, if there are any. Could there be other balanced heights that are worse? And is there a best choice at all? For these questions one needs a picture, and it has nothing to do with hills.

# The right angle
@ How does one recognise the nearest point?

Put the five measured numbers into one list, $x = (33, 25, 51, -15, -41)$. Each choice of heights also gives a list of five numbers, the ones that *would* have been measured without mistakes. These lists form a set $U$. If one adds two of them, one gets such a list, and if one multiplies one by a number, too. So $U$ is a *subspace*. It has three dimensions, as one can choose three heights, inside a space of five. The measured list does not lie in it. We look for the point of $U$ that is nearest to $x$.

For lists $x = (x_1, \dots, x_n)$ and $y = (y_1, \dots, y_n)$ let
$$x \cdot y = x_1y_1 + \dots + x_ny_n, \qquad |x| = \sqrt{x \cdot x} .$$
In the plane and in space $|x|$ is the ordinary length. Two lists with $x \cdot y = 0$ are called *perpendicular*.

:::try pythagoras
Why is this a good name? Compare $|x + y|^2$ with $|x|^2 + |y|^2$.
+++ Ours
Multiplying out gives $|x + y|^2 = |x|^2 + 2\,x \cdot y + |y|^2$. So $|x + y|^2 = |x|^2 + |y|^2$ holds exactly if $x \cdot y = 0$. That is the theorem of Pythagoras and its converse. So in the plane and in space the word has its usual meaning, and in five dimensions we take this as its meaning.
:::

:::piece foot
:::

*The point $p = s\,u + t\,v$ lies in the plane of the arrows $u$ and $v$.* Move it to the place that is nearest to $x$. Look at the two products while you do it.

:::law The right angle
Let $U$ be a subspace, $x$ any point and $p$ a point of $U$. Then $p$ is nearest to $x$ among all points of $U$ if and only if $x - p$ is perpendicular to every element of $U$. There is at most one such $p$.
:::

:::try law
Prove it.
+++ A hint
Any other point of $U$ is $p + u$ with an element $u$ of $U$. How far is it from $x$?
+++ Another hint
For the other direction look at $p + hu$ with small $h$, as we did on the hill.
+++ Ours
Let $x - p$ be perpendicular to $U$, and let $p + u$ be another point of $U$. Then $x - (p + u) = (x - p) - u$, and by Pythagoras
$$|x - (p + u)|^2 = |x - p|^2 + |u|^2 .$$
So every other point of $U$ is farther away. This also shows that there is at most one.

Conversely suppose that $(x - p) \cdot u \neq 0$ for some $u$ in $U$. For a number $h$
$$|x - (p + hu)|^2 = |x - p|^2 - 2h\,(x - p) \cdot u + h^2|u|^2 .$$
With $h = \frac{(x - p) \cdot u}{|u|^2}$ this is $|x - p|^2 - \frac{((x - p) \cdot u)^2}{|u|^2}$. So $p + hu$ is nearer.
:::

:::try hillagain
What does the law say about the hill? Answer the question whether balanced heights can be bad.
+++ A hint
$U$ consists of all combinations of three lists: one for lifting $A$ alone by one metre, one for $B$, and one for $C$.
+++ Ours
To lift $A$ by one metre changes the list by $(1, -1, 0, 0, 0)$: more on the way that leads to $A$, less on the way that leads away. That $x - p$ is perpendicular to this list says that the first red number is equal to the second, and that is the balance at $A$. The same holds for $B$ and $C$. So balanced heights are exactly those for which $x - p$ is perpendicular to $U$. By the law they are the best, and there are no others.
:::

## Is there always one?

For a line it is easy to calculate. Let $u \neq 0$. The point $tu$ is nearest to $x$ if $(x - tu) \cdot u = 0$, so for
$$t = \frac{x \cdot u}{u \cdot u} .$$
This point is called the *shadow* of $x$ on the line.

:::try average
Which list with $n$ equal entries is nearest to $x = (x_1, \dots, x_n)$?
+++ Ours
The lists with equal entries are the multiples of $u = (1, 1, \dots, 1)$. So $t = \frac{x_1 + \dots + x_n}n$, the ordinary average. If ten people measure the same height, and one corrects as little as possible in the sense of squares, one takes the average.
:::

:::try shadows
In the picture $u = (1, 1, 0)$, $v = (0, 1, 1)$ and $x = (3, 0, 3)$. Take the shadow of $x$ on the line of $u$ and that on the line of $v$, and add them. Do you get the nearest point of the plane? When does it work?
+++ Ours
Both shadows have $t = \frac32$, and the sum is $\left(\frac32, 3, \frac32\right)$. The nearest point is $u + v = (1, 2, 1)$, since $x - (1, 2, 1) = (2, -2, 2)$ is perpendicular to $u$ and $v$. So it is wrong. The two arrows look partly in the same direction, and this part was counted twice.

If $u$ and $v$ are perpendicular, it works. Let $p = su + tv$ be the sum of the shadows. Then $(x - p) \cdot u = x \cdot u - s\,u \cdot u - t\,v \cdot u = 0$, because $v \cdot u = 0$ and $s\,u \cdot u = x \cdot u$. The same for $v$.
:::

So one looks for perpendicular arrows. If $u_1, \dots, u_k$ are perpendicular to one another and not $0$, and $w$ does not lie in the space that they span, subtract from $w$ the sum of its shadows on them. What is left is perpendicular to all of them and not $0$, and together with them it spans the same as $w$ together with them. In this way every space of finite dimension gets perpendicular arrows, one after the other, and with them the nearest point.

:::law It exists
Let $U$ be a subspace of finite dimension. Then for each $x$ there is exactly one nearest point $p$ in $U$. If $u_1, \dots, u_k$ are perpendicular to one another, not $0$, and span $U$, then
$$p = \frac{x \cdot u_1}{u_1 \cdot u_1}\,u_1 + \dots + \frac{x \cdot u_k}{u_k \cdot u_k}\,u_k .$$
:::

:::read R:dev.lin.nearest.best.three-points | Which line is best when three points do not lie on one?
The same right angle for a line through measured points, and the equations that one solves in practice.
:::

:::try guess
In a class there are $30$ pupils. You know the height of each. Somebody will be chosen, and you will only be told the *age*. You may prepare one guess for each age. How do you guess the height so that the squares of your mistakes, added over all pupils, are as small as possible?
+++ A hint
A plan for guessing is a list with $30$ entries in which pupils of the same age have the same entry.
+++ Ours
These lists form a subspace. It is spanned by the lists that have $1$ for all pupils of one age and $0$ for the others. They are perpendicular to one another, as no pupil has two ages. So the formula says: for each age take the average height of the pupils of this age.

So "the average of those of whom I know the same" is a nearest point. The remaining mistake is perpendicular to everything that can be calculated from the age.
:::

:::answer 0
A first answer. **What does one do when nothing fits?** Say what is given up and what is kept.
:::

# Electricity is lazy
@ How does a current know where to go?

Five equal wires connect the four places of the hill. At $S$ eight amperes flow in, at $A$ they flow out. In between the current may divide itself in many ways. The only condition is that at $B$ and at $C$ as much leaves as arrives.

:::piece flow
:::

*Set how much goes over $B$ and how much of this makes the detour over $C$.* Each wire becomes warm. The heat is the square of its current. Make the heat of all wires together as small as possible.

:::try lazy
Find the smallest heat. Then try to write a height at each place, so that the current in each wire is the difference of the heights at its ends.
+++ Ours
With $3$ over $B$, one of them over $C$, the heat is $5^2 + 3^2 + 2^2 + 1^2 + 1^2 = 40$. Heights: $A$ has $0$, $B$ has $3$, $C$ has $4$ and $S$ has $5$. From $S$ to $A$ there flow $5$, from $S$ to $B$ flow $2$, from $S$ to $C$ and from $C$ to $B$ one each, and from $B$ to $A$ flow $3$.

For other divisions there are no such heights.
:::

That is what a real current does. It follows the law of Ohm: there is a height at each place, called voltage, and in a wire of resistance $1$ the current is the difference of the heights at its ends. No wire knows anything about the total heat. And yet the total is the smallest that is possible.

:::law The lazy current
Let currents of given sizes flow into a net of finitely many equal wires and out of it at given places. Among all ways to divide the current in which nothing is lost at any place, exactly one has the least heat, if there is any way at all. It is the only one that belongs to heights.
:::

:::try prooflazy
Prove it.
+++ A hint
The difference of two divisions is a list of currents in which *everywhere* as much arrives as leaves. These lists form a subspace $R$.
+++ Another hint
The current that runs once round a ring is in $R$. What does it mean to be perpendicular to it?
+++ Ours
Let $f_0$ be one division. All others are $f_0 - r$ with $r$ in $R$, and the heat is $|f_0 - r|^2$. So we look for the point $r$ of $R$ that is nearest to $f_0$. There is exactly one, and $f = f_0 - r$ is perpendicular to $R$.

So $f$ is perpendicular to the current that runs once round a ring. This says that the numbers of $f$ along the ring, with signs, have the sum $0$. So one can define heights: in each connected part of the net choose a place and give it the height $0$, walk from there to any other place, and subtract the currents that one goes along with. It does not matter which way one takes, because two ways together make rounds. So $f$ belongs to heights.

Conversely let a division $f$ belong to heights, and let $r$ be in $R$. In $f \cdot r$ the height of each place occurs with the factor "what $r$ carries away minus what it brings", and that is $0$. So $f \cdot r = 0$, and $f$ is perpendicular to $R$. By the law of the right angle it has the least heat.
:::

Now compare this with the hill. There we had lists that come from heights, and the mistakes were lists in which everywhere as much arrives as leaves. Here we have such lists as well, with the roles exchanged.

:::try both
Show: every list of numbers on the ways of a net is in exactly one way a sum of a list that comes from heights and a list in which everywhere as much arrives as leaves.
+++ Ours
Let $x$ be the list, and $U$ the space of the lists that come from heights. Let $p$ be the point of $U$ that is nearest to $x$. Then $x - p$ is perpendicular to $U$, and we saw for the hill that this means balance at every place. So $x = p + (x - p)$ is such a sum. (We had left out the balance at $S$. It follows from the others, because each way arrives somewhere and leaves somewhere.)

If $x = p + r = p' + r'$ are two such sums, then $p - p' = r' - r$ lies in both spaces. So it is perpendicular to itself, and its length is $0$.
:::

So the two problems are one. Whoever wants the best heights throws away the part that runs round. Whoever wants the lazy current throws away the part that comes from heights. For the total one does not need new ideas, only the right angle.

:::try volt
Show that the heat of the lazy current is the current that flows in at $S$, times the difference of the heights of $S$ and $A$. Test it with the numbers above.
+++ A hint
In each wire the heat is the current times the difference of heights. Collect what belongs to one place.
+++ Ours
The heat is the sum over all wires of the current $i$ times $h_{\text{start}} - h_{\text{end}}$. In this sum the height of a place has the factor "what leaves minus what arrives through the wires". That is $0$ at $B$ and at $C$. At $S$ it is $8$, because eight amperes come in from outside, and at $A$ it is $-8$. So the heat is $8h_S - 8h_A = 8 \cdot 5 = 40$.

So for one ampere the heat is the difference of heights between the two places.
:::

:::try wire
One adds a wire to the net, somewhere. The same current flows in and out. Can the heat become larger? What does this mean for the *resistance* between two places, which is the heat for one ampere?
+++ A hint
Is the old division still allowed?
+++ Ours
In the new net the old division is still allowed, with no current in the new wire. The least heat among more possibilities is at most the least heat among fewer. So the heat does not become larger, and an additional wire never makes the resistance between two places larger. To prove this by calculating the currents in both nets would be tiresome.
:::

# Looking through
@ How does one see what is inside, if one sees only sums?

A ray goes through the body and arrives weaker than it was. How much weaker depends on everything that lay in its way, and what one measures is a *sum* along a line. Many rays from many directions give many sums. From these one wants the picture.

Let the picture be a table of $8 \cdot 8$ squares, light or dark. It is a list of $64$ unknown numbers. Each ray gives one equation: the sum of the squares on this line is so and so much.

:::piece scan
:::

*Begin with an empty picture and correct it, one direction after the other.* For each ray the picture is changed as little as possible so that its sum becomes right. Then open the box.

:::try ray
The eight numbers on a ray have the sum $s$, but it should be $b$. Which is the smallest change that puts it right? More generally: which point with $a \cdot x = b$ is nearest to a given $x$, where $a \neq 0$ is a list of numbers?
+++ Ours
For the ray everybody gets the same, $\frac{b - s}8$. That is the hill with eight stations.

In general, a point $y$ with $a \cdot y = b$ has to be reached from $x$. The nearest one is in the direction of $a$:
$$y = x + \frac{b - a \cdot x}{a \cdot a}\,a .$$
One has $a \cdot y = b$. For any other point $z$ with $a \cdot z = b$ the difference $z - y$ is perpendicular to $a$, so to $y - x$, and by Pythagoras $|z - x|^2 = |y - x|^2 + |z - y|^2$.
:::

If one puts the columns right, one spoils the rows. If one puts the rows right again, one spoils the columns. Does one get anywhere?

:::try closer
Let $z$ be a picture for which *all* sums are right, the true one for example. Show that no step takes us farther away from $z$. By how much do we come nearer?
+++ Ours
In a step we go from $x$ to the nearest point $y$ of the set of all points with $a \cdot y = b$. The picture $z$ belongs to this set. We just saw
$$|z - y|^2 = |z - x|^2 - |y - x|^2 .$$
So the square of the distance to $z$ becomes smaller by the square of the step. That is true for every $z$ that has all sums right, though we do not know any of them.
:::

:::law Again and again
Let $a_1 \cdot x = b_1, \dots, a_k \cdot x = b_k$ be finitely many equations for lists of $n$ numbers, all $a_i \neq 0$, which have a common solution. Begin at any point $x_0$ and go in turn to the nearest solution of the first, the second, …, the last equation, then again of the first, and so on. The points come arbitrarily near to a common solution, namely to the one that is nearest to $x_0$.
:::

:::try kaczmarz
Prove it.
+++ A hint
Let $z$ be the common solution that is nearest to $x_0$. Where do the differences $x - z$ lie, for all points $x$ of the way?
+++ Another hint
One round of the method makes a difference $e$ into $Te$, with a linear map $T$. Show that $|Te| < |e|$ for $e \neq 0$ in the space of the first hint. What does one get for all $e$ with $|e| = 1$ together?
+++ Ours
Let $W$ be the space spanned by $a_1, \dots, a_k$, and $z$ the common solution nearest to $x_0$. If $d$ is perpendicular to all $a_i$, then all $z + hd$ are common solutions too, so $x_0 - z$ is perpendicular to $d$. So $x_0 - z$ is perpendicular to everything that is perpendicular to $W$. So it lies in $W$. (Its nearest point $w$ in $W$ leaves a rest that is perpendicular to $W$, and so to $x_0 - z$ and to $w$, and so to itself.) Each step adds a multiple of some $a_i$. So all differences $x - z$ lie in $W$.

A step takes $e = x - z$ to $e - \frac{a \cdot e}{a \cdot a}a$. So one round is a linear map $T$ on $W$. By the last problem $|Te| \leq |e|$, and if there is equality, every step was $0$, so $e$ is perpendicular to all $a_i$. An $e$ in $W$ with this property is perpendicular to itself, so $e = 0$. So $|Te| < |e|$ for all $e \neq 0$ in $W$.

The elements of $W$ with length $1$ form a closed and bounded set in finitely many dimensions. So on it the continuous function $|Te|$ has a largest value $q$, and $q < 1$. After $m$ rounds the distance to $z$ is at most $q^m|x_0 - z|$. In between it does not grow.
:::

The Polish mathematician Stefan Kaczmarz published this method in 1937. In 1970 Richard Gordon, Robert Bender and Gabor Herman found it again, to make pictures from rays. It needs hardly any memory, since it looks at only one equation at a time.

## If the sums are wrong

A real ray is not measured exactly. Then the equations contradict each other, as the three people on the hill did, and there is no picture that fits all of them. What does the method do now?

:::try jump
The simplest case: one unknown number $x$, and two equations, $x = 0$ and $x = 2$. What happens if one goes in turn to the solution of the one and of the other? What happens if one goes only a small part $\lambda$ of the way each time?
+++ Ours
With whole steps one jumps to and fro between $0$ and $2$ for ever. Each equation pulls everything to its side.

With a part $\lambda$ of the way, one step makes $(1 - \lambda)x$ from $x$, and the next one makes $y + \lambda(2 - y)$ from $y = (1 - \lambda)x$. Together that is $(1 - \lambda)^2x + 2\lambda$. This is a map that brings numbers nearer to each other by the factor $(1 - \lambda)^2$, for $0 < \lambda < 1$, and the number that does not move is $x = \frac{2\lambda}{1 - (1 - \lambda)^2} = \frac2{2 - \lambda}$. For small $\lambda$ it is almost $1$, the middle, and this is the number for which the sum of the squares of the two mistakes is smallest.
:::

So there are two different things that one may want to have as small as possible. If *no* picture fits, one looks among the lists of sums that belong to pictures for the one that is nearest to what was measured. If *many* pictures fit, one looks among them for the one that is nearest to the empty one. One can do both, first the one and then the other, and gets exactly one picture in every case. Both times it is a right angle that decides.

:::try angle
Two lines through $0$ in the plane form an angle $\theta$, with $0 < \theta \leq 90$ degrees. One goes from a point of the first to the nearest point of the second, then back to the nearest of the first, and so on. How fast does one come to $0$?
+++ Ours
The nearest point of the other line is the foot of a right angle. So the distance from $0$ is multiplied by $\cos\theta$ in each step. After $m$ steps it is $\cos^m\theta$ times what it was. For $90$ degrees one step is enough. For $1$ degree one step brings only the factor $0.99985$, and one needs over $4500$ steps for half the way. If two equations say almost the same, the method is slow.
:::

:::try ghost
With rows and columns only, the picture was not the right one, though all sums were right. Find a change of the picture that no row and no column notices. Is there one that is not noticed by the two slanting directions either?
+++ Ours
Add $1$ to the squares in two opposite corners of a rectangle, and subtract $1$ from those in the two others. Each row and each column that is touched gets $+1$ and $-1$.

For the two slanting directions one can take the same pattern turned by $45$ degrees, $+1$ at the top and at the bottom, $-1$ at the left and at the right. To hide from all four, let the first pattern be painted at each of the four places of the second one, with the sign of that place. Each ray of the four directions meets signs that cancel, in the small pattern or in the large one. One needs room for it, but with finitely many directions and a large enough picture there are always such ghosts.

The method has chosen, among all pictures with the right sums, the one that is nearest to the empty picture. If there is a ghost, one cannot do better without knowing more about the picture. So one takes many directions.
:::

:::answer 1
**What does one do when nothing fits?** And what if too much fits, as for the picture seen from two sides?
:::

# A missing power
@ Can a function be a point?

Now let the points be functions, on the interval from $0$ to $1$. One can add them and multiply them by numbers. For a list we added the products of the entries. For functions we integrate:
$$f \cdot g = \int_0^1 f(x)\,g(x)\,dx, \qquad |f| = \sqrt{f \cdot f} .$$
So the distance of two functions is small if the square of their difference is small on average. We allow continuous functions. If $f$ is one of them and not everywhere $0$, then $f \cdot f > 0$. In the proof of the right angle we used nothing but such rules. *So it holds here too, and nobody has to prove it again.*

:::try constant
Which constant function is nearest to $f(x) = x$? How large is the distance?
+++ Ours
$x - c$ must be perpendicular to the function $1$: $\int_0^1 (x - c)\,dx = \frac12 - c = 0$. So $c = \frac12$, and the square of the distance is $\int_0^1 \left(x - \frac12\right)^2dx = \frac1{12}$.
:::

:::read R:dev.lin.nearest.steps.parabola-and-lines | Which line is nearest to a parabola?
How one gets perpendicular polynomials one after the other, with the lines and parabolas in pictures.
:::

Now take only some of the powers $1, x, x^2, x^3, \dots$, and ask for one that is missing. How well can it be replaced by the others?

:::piece powers
:::

*Choose the missing power, and press the powers that may be used.* You see the best replacement and its distance. Can you make the distance smaller than $0.001$?

:::try formula
Which additional power helps most? How does the distance change if one adds a power $x^n$, in the case that you already have some? Test it: one power is allowed, then a second one.
+++ A hint
Look at the *factor* by which the distance is multiplied. Does it depend on the powers that you had before?
+++ Ours
The nearer $n$ is to the missing $m$, the more it helps. If one adds $x^n$, the distance is always multiplied by the same factor, whatever was there before:
$$\frac{|m - n|}{m + n + 1} .$$
Without any power the distance is $|x^m| = \frac1{\sqrt{2m + 1}}$.
:::

:::law The distance of a missing power
Let $m, n_1, \dots, n_k$ be different whole numbers, none of them negative. The distance of $x^m$ from the nearest combination of $x^{n_1}, \dots, x^{n_k}$ is
$$\frac1{\sqrt{2m + 1}} \cdot \frac{|m - n_1|}{m + n_1 + 1} \cdots \frac{|m - n_k|}{m + n_k + 1} .$$
:::

:::try rational
Prove it. Let $f = x^m - c_1x^{n_1} - \dots - c_kx^{n_k}$ be the difference to the nearest combination, and look at the function $R(s) = \int_0^1 f(x)\,x^s\,dx$ for $s \geq 0$.
+++ A hint
As a function of $s$, $R$ is a sum of fractions $\frac1{m + s + 1}$, $\frac{c_i}{n_i + s + 1}$. Where is it $0$, and why?
+++ Another hint
Bring everything to one denominator. Which degree has the numerator? To find the one unknown factor, multiply by $m + s + 1$ and put $s = -m - 1$.
+++ Ours
One has $R(s) = \frac1{m + s + 1} - \frac{c_1}{n_1 + s + 1} - \dots - \frac{c_k}{n_k + s + 1}$. On one denominator the numerator is a polynomial of degree at most $k$. As $f$ is perpendicular to each $x^{n_i}$, it is $0$ for $s = n_1, \dots, n_k$. So
$$R(s) = c\,\frac{(s - n_1) \cdots (s - n_k)}{(s + m + 1)(s + n_1 + 1) \cdots (s + n_k + 1)}$$
with a number $c$. This is an equation between fractions of polynomials and holds for all $s$ where the denominator is not $0$. Multiply both forms of $R$ by $s + m + 1$ and put $s = -m - 1$. From the first form one gets $1$, from the second
$$c\,\frac{(-m-1-n_1) \cdots (-m-1-n_k)}{(n_1 - m) \cdots (n_k - m)} .$$
Turn the sign of every factor, above and below. So
$$1 = c\,\frac{(m + n_1 + 1) \cdots (m + n_k + 1)}{(m - n_1) \cdots (m - n_k)} .$$
So $c$ is the product of all $\frac{m - n_i}{m + n_i + 1}$.

Finally $f \cdot f = f \cdot x^m$, because $f$ is perpendicular to the other powers. So the square of the distance is
$$R(m) = \frac c{2m + 1} \cdot \frac{(m - n_1) \cdots (m - n_k)}{(m + n_1 + 1) \cdots (m + n_k + 1)} ,$$
and that is the square of the product in the law.
:::

## Which powers are enough?

Now one may use infinitely many powers, but in each combination only finitely many. The distance can be made as small as one likes exactly if the product of all factors $\frac{|m - n|}{m + n + 1}$ goes to $0$. For $n > m$ the factor is
$$1 - \frac{2m + 1}{m + n + 1} .$$

:::try sum
Let $a_1, a_2, \dots$ be numbers with $0 < a_i < 1$. Show that the products $(1 - a_1) \cdots (1 - a_k)$ go to $0$ if the sum of all $a_i$ is infinite, and that they do not if the sum is finite.
+++ A hint
$1 - a \leq e^{-a}$. For the second part leave out finitely many factors, so that the sum of the others is at most $\frac12$, and compare $(1 - a)(1 - b)$ with $1 - a - b$.
+++ Ours
As $1 - a \leq e^{-a}$, the product is at most $e^{-(a_1 + \dots + a_k)}$. If the sum grows without bound, this goes to $0$.

If the sum is finite, there is a place from which on all further $a_i$ together are at most $\frac12$. For numbers between $0$ and $1$ one has $(1 - a)(1 - b) \geq 1 - a - b$, and, one factor after the other, the product of these further factors is at least $1 - \frac12$. The finitely many factors before are positive numbers. So the products stay above a positive number.
:::

:::law Enough powers (Müntz)
Let $n_1 < n_2 < \dots$ be infinitely many whole numbers, none of them negative, and let $m \geq 0$ be a whole number that is not among them. The power $x^m$ can be approximated as well as one likes by combinations of $x^{n_1}, x^{n_2}, \dots$, in the sense of our distance, if and only if the sum of all $\frac1{n_i}$ with $n_i > 0$ is infinite.
:::

:::try primes
Are the powers $x^2, x^3, x^5, x^7, x^{11}, \dots$ enough, with the primes as exponents? Are $x, x^4, x^9, x^{16}, \dots$ enough?
+++ A hint
Leonhard Euler showed in 1737 that the sum $\frac12 + \frac13 + \frac15 + \frac17 + \dots$ over all primes is infinite.
+++ Ours
The primes are enough. So $x^4$, $x$ and even the constant function $1$ can be replaced as well as one likes by powers with prime exponents.

The squares are not enough, since $1 + \frac14 + \frac19 + \dots$ is finite. For $m = 2$, for example, there is a positive number that the distance never gets below, however many squares one takes.
:::

The theorem was proved by Herman Müntz in 1914. It says that the primes are *numerous* in a sense in which the squares are not, and it says it about curves. If all powers can be replaced, then so can all polynomials, and with them all continuous functions, because every continuous function on the interval can be approximated by polynomials.

## Another product

We may choose what we mean by perpendicular, as long as the rules are kept. A rope is fixed at two ends at the same height and loaded with something. Its form is a function $f$ on the interval with $f(0) = f(1) = 0$. For two such functions, smooth or with finitely many bends, let
$$\langle f, g \rangle = \int_0^1 f'(x)\,g'(x)\,dx .$$
So two functions are near to each other now if their *slopes* are. The product of $f$ with itself is $0$ only if the slope is $0$ everywhere apart from the bends, and then $f = 0$, because it begins with $0$.

:::try bends
Choose finitely many places between $0$ and $1$. Let $U$ be the functions of our kind that are straight between neighbouring places and may have a bend at each of them. Which function $p$ in $U$ is nearest to $f$ in the new sense? Guess, and then prove it with the right angle.
+++ A hint
What is $\int f'(x)\,q'(x)\,dx$ over a piece on which $q$ is straight?
+++ Ours
It is the one that *agrees with $f$ at all chosen places*. Let $p$ be this function and $q$ any function in $U$. On a piece from $a$ to $b$ the slope $q'$ is a constant $m$, and
$$\int_a^b (f - p)'(x)\,m\,dx = m\,\bigl((f - p)(b) - (f - p)(a)\bigr) = 0 ,$$
because $f$ and $p$ agree at $a$ and $b$. So $f - p$ is perpendicular to all of $U$.
:::

With another product another point is the nearest. This one has an advantage that one does not see at once. If the load $g(x)$ is known, then the rope follows the law $-f'' = g$, in suitable units and for small slopes. Then $\langle f, q \rangle = \int_0^1 g(x)\,q(x)\,dx$ for all $q$ in $U$, as one sees by integrating by parts on each piece. So one can calculate all products of $f$ with the functions in $U$ *without knowing* $f$. And from these products one gets the nearest point. In the same way engineers calculate how a bridge bends, before it is built.

:::answer 2
**What does one do when nothing fits?** Now also for functions. What have the hill, the current and the missing power in common?
:::

# Nearer and nearer
@ Is there a nearest point at all?

For subspaces of finite dimension we calculated the nearest point. All polynomials together are a subspace of the continuous functions, but not of finite dimension.

:::try nonearest
Let $f(x) = \left|x - \frac12\right|$, a line with a bend. Show that no polynomial is nearest to it.
+++ A hint
Every continuous function on the interval can be approximated by polynomials as well as one likes.
+++ Ours
Suppose that $p$ were the nearest polynomial, at the distance $d$. As one can come as near as one likes, $d$ is not positive, so $d = 0$ and $p = f$ on the whole interval. But $f$ is equal to $\frac12 - x$ on the first half. A polynomial that agrees with a line at infinitely many places is this line everywhere. So $p(1) = -\frac12$, and $f(1) = \frac12$.
:::

So there are always nearer ones, and none is the nearest. The polynomials have holes, as the fractions have holes on the line of numbers: one comes as near to $\sqrt2$ as one likes, and there is no nearest fraction.

One wants to know when this cannot happen. The following equation looks harmless, and everything follows from it.

:::try parallelogram
Let $p$ and $q$ be two points and $m = \frac{p + q}2$ the one in the middle. Show for every $x$
$$|x - p|^2 + |x - q|^2 = 2|x - m|^2 + \tfrac12|p - q|^2 .$$
What does it say about two points that are both almost nearest to $x$?
+++ Ours
Let $a = x - m$ and $b = \frac{p - q}2$. Then $x - p = a - b$ and $x - q = a + b$. Multiplying out gives $|a - b|^2 + |a + b|^2 = 2|a|^2 + 2|b|^2$, because the mixed terms cancel. And $2|b|^2 = \frac12|p - q|^2$.

Let $d$ be the greatest lower bound of the distances from $x$ to the points of a subspace. The middle of two of its points belongs to it as well, so $|x - m| \geq d$. If $|x - p|^2$ and $|x - q|^2$ are both at most $d^2 + \varepsilon$, then $\frac12|p - q|^2 \leq 2\varepsilon$. So *two points that are almost nearest are near to each other.*
:::

So if one chooses better and better points, they move closer and closer together. They run towards something. The only question is whether this something belongs to the set.

:::law No holes
Let $U$ be a set with at least one point that contains with two points always the one in the middle. Suppose that $U$ has no holes: whenever points of $U$ come arbitrarily close to one another, they come arbitrarily close to a point of $U$. Then for every $x$ there is exactly one nearest point in $U$.
:::

:::try noholes
Finish the proof. (That points $p_1, p_2, \dots$ come arbitrarily close to one another means: for every $\varepsilon > 0$ all of them from some place on are at most $\varepsilon$ apart.)
+++ Ours
Let $d$ be the greatest lower bound of the distances from $x$ to points of $U$. Choose $p_k$ in $U$ with $|x - p_k|^2 \leq d^2 + \frac1k$. For $k, l \geq N$ we get $|p_k - p_l|^2 \leq \frac4N$. So they come arbitrarily close to one another, and there is a $p$ in $U$ to which they come arbitrarily close. Then $|x - p| \leq |x - p_k| + |p_k - p|$ for every $k$, so $|x - p| \leq d$, and $p$ is a nearest point.

If $q$ were another one, the equation with $\varepsilon = 0$ gives $|p - q|^2 \leq 0$.
:::

Lists of finitely many numbers have no holes, and subspaces of finite dimension have none. The continuous functions with our distance have holes. One fills them, as one fills the holes between the fractions, and gets a larger space in which every subspace that contains its limits has nearest points. David Hilbert and his pupils began to work with such spaces at the beginning of the twentieth century. There one can do with infinitely many equations what we did with five.

:::try gap
Consider all lists $(x_1, x_2, \dots)$ of infinitely many numbers for which $x_1^2 + x_2^2 + \dots$ is finite. Let $U$ be the lists of which only finitely many entries are not $0$. Which point of $U$ is nearest to $x = \left(1, \frac12, \frac14, \frac18, \dots\right)$?
+++ Ours
None. If one takes over the first $k$ entries and then puts zeros, the square of the distance is $\frac1{4^k} + \frac1{4^{k+1}} + \dots = \frac43 \cdot \frac1{4^k}$. That becomes as small as one likes. But the distance $0$ is not reached, because $x$ does not belong to $U$. The subspace $U$ has holes, and $x$ sits in one of them.
:::

# Other distances
@ What if one does not take squares?

Until now we added squares. Why not the changes themselves, without their signs? Or why not look only at the largest one? For a list $x$ there are other measures of size:
$$|x|_1 = |x_1| + \dots + |x_n|, \qquad |x|_\infty = \text{the largest of } |x_1|, \dots, |x_n| .$$

:::piece lengths
:::

*Let the shape around $x$ grow until it touches the line.* Where it touches, there are the nearest points. Turn the line, and change the shape.

:::try corners
For which lines is there more than one nearest point, if one measures with $|\cdot|_1$? For which with $|\cdot|_\infty$? What happens with a circle?
+++ Ours
The points at the distance $r$ from $x$ form a square that stands on a corner for $|\cdot|_1$, and one that lies on a side for $|\cdot|_\infty$. If the line is parallel to a side of this square, it touches along the whole side, and all points of the side are nearest. For $|\cdot|_1$ these are the lines that rise or fall by $45$ degrees, for $|\cdot|_\infty$ the level and the upright ones.

A circle has no side, and a line touches it in one point. That is what the equation with the middle says: between two points at the same distance from $x$ the middle is nearer.
:::

:::try median
Five people measure the same length and find $10.1$, $10.2$, $10.2$, $10.4$ and $19.6$. Which single number is nearest to these five in the sense of squares, in the sense of $|\cdot|_1$, and in the sense of $|\cdot|_\infty$?
+++ A hint
For $|\cdot|_1$ begin with some number and push it a little to the right. How many of the five distances become larger, how many smaller?
+++ Ours
For squares it is the average, $\frac{60.5}5 = 12.1$. For the largest distance it is the middle between the smallest and the largest number, $14.85$.

For $|\cdot|_1$ it is the number in the middle of the ordered list, $10.2$. If one stands to the left of it, there are at least three numbers to the right, or at the place where one is going, and at most two behind. So by going to the right one wins more than one loses, and from the right it is the same.

One of the five has made a gross mistake. The sum of the distances hardly notices it, the squares do, and the largest distance looks at nothing else. So it depends on what kind of mistakes one expects.
:::

So squares are a decision. What they have for them is the right angle. With them the nearest point depends *linearly* on $x$: if one adds two problems, one may add their solutions. That is why one can calculate it by solving equations.

All of this rests on the equation with the middle. We got it by multiplying out. Can it hold for a size that comes from no product? With $a = x - m$ and $b = \frac{p - q}2$ it says
$$|a + b|^2 + |a - b|^2 = 2|a|^2 + 2|b|^2 .$$
[Pascual Jordan and John von Neumann showed](A:lin.nearest.parallelogram) in 1935 that one can also go back.

:::law The middle makes the product
Let every point $x$ of a space have a size $|x|$, which is positive for $x \neq 0$. Let $|cx|$ be $|x|$ times the number $c$ without its sign, for every number $c$. If the equation above holds for all $a$ and $b$, then there is a product with $x \cdot x = |x|^2$ for which one may multiply out: $x \cdot y = y \cdot x$, $(x + y) \cdot z = x \cdot z + y \cdot z$ and $(cx) \cdot y = c\,(x \cdot y)$.
:::

If there is such a product, then $|x + y|^2 = |x|^2 + 2\,x \cdot y + |y|^2$. So there is only one possibility, and we take it as the definition:
$$x \cdot y = \tfrac12\left(|x + y|^2 - |x|^2 - |y|^2\right) .$$
Then $x \cdot y = y \cdot x$, and $x \cdot x = \frac12\left(4|x|^2 - 2|x|^2\right) = |x|^2$.

:::try additive
Show that $(x + y) \cdot z = x \cdot z + y \cdot z$.
+++ A hint
Written out, one has to show that $|x + y + z|^2 = |x + y|^2 + |x + z|^2 + |y + z|^2 - |x|^2 - |y|^2 - |z|^2$.
+++ Another hint
Use the equation for the pairs $x + y$ and $z$, then $x$ and $y - z$, then $x + z$ and $y$.
+++ Ours
The three pairs give
$$|x + y + z|^2 + |x + y - z|^2 = 2|x + y|^2 + 2|z|^2,$$
$$|x + y - z|^2 + |x - y + z|^2 = 2|x|^2 + 2|y - z|^2,$$
$$|x + z + y|^2 + |x + z - y|^2 = 2|x + z|^2 + 2|y|^2 .$$
Take the first and the third together, and take away the second. On the left $2|x + y + z|^2$ remains. On the right use the equation once more, $|y - z|^2 = 2|y|^2 + 2|z|^2 - |y + z|^2$. Half of it is what the hint asks for.
:::

:::try numbers
Show that $(cx) \cdot y = c\,(x \cdot y)$ for every number $c$. Begin with whole numbers and fractions.
+++ A hint
For fractions $t$ one now knows that $|tx + y|^2 = t^2|x|^2 + 2t\,x \cdot y + |y|^2$, and this is never negative. What does it say about the size of $x \cdot y$?
+++ Ours
From the rule for sums we get $(nx) \cdot y = n\,(x \cdot y)$ for the whole numbers $n$, also for the negative ones, because for the point $0$ the definition gives $0 \cdot y = 0$. And $n$ times $\left(\frac mn x\right) \cdot y$ is $(mx) \cdot y = m\,(x \cdot y)$. So the rule holds for fractions.

The expression in the hint is not negative for any fraction $t$. As every number has fractions as near to it as one likes, it is not negative for any number $t$. If $x \neq 0$, put $t = -\frac{x \cdot y}{|x|^2}$. This gives $(x \cdot y)^2 \leq |x|^2\,|y|^2$, and for $x = 0$ it is clear.

Now let $c$ be any number and $r$ a fraction near it. Then
$$(cx) \cdot y - c\,(x \cdot y) = \big((c - r)x\big) \cdot y - (c - r)\,(x \cdot y) .$$
Without the sign, each of the two terms on the right is at most $|x|\,|y|$ times the distance of $c$ and $r$. This is as small as one likes, and the left side does not depend on $r$. So the left side is $0$.
:::

So whoever wants the equation with the middle has no other choice than a product. For $|\cdot|_1$ and $|\cdot|_\infty$ there is none: with $a = (1, 0)$ and $b = (0, 1)$ the right side is $4$, and the left side is $8$ for the first and $2$ for the second.

## Only whole numbers

One can also change the set in which one looks. Take two arrows $u$ and $v$ in the plane and allow only *whole* multiples of them, $mu + nv$. These points form a grid. Which one is nearest to a given point $x$?

:::piece grid
:::

*The same grid, with short arrows and with long ones.* The ring marks the point that one gets if one writes $x = su + tv$ and rounds $s$ and $t$. Look for places of $x$ where this is not the nearest point.

:::try rounding
If $u$ and $v$ are perpendicular, rounding gives a nearest point. Why? What can one say in general about the distance between $x$ and the rounded point?
+++ Ours
If they are perpendicular, the square of the distance from $su + tv$ to $mu + nv$ is $(s - m)^2|u|^2 + (t - n)^2|v|^2$. One can make each of the two parts as small as possible by itself, and that means to round.

In general the difference is $au + bv$ with $a$ and $b$ between $-\frac12$ and $\frac12$. So its length is at most $\frac12(|u| + |v|)$. For short arrows that is not bad. For long ones that lie almost in the same direction it may be far from the best.
:::

In the plane one can always find short arrows quickly. In a hundred dimensions this is another matter. Every grid there has endlessly many systems of arrows, short and long ones, and if somebody gives you the long ones, it seems hopeless to find the nearest point. If one had a quick method that always finds it, one could solve quickly all problems whose solutions can be checked quickly. Hardly anybody believes that this is possible. New methods for sending secrets rest on it: the owner has short arrows, and the public gets the long ones.

It is worth looking at this for a moment. If one may take all numbers, the nearest point is a matter of a few equations. If one may take only the whole ones, it is one of the hardest problems that we know. Between two whole numbers the middle is missing.

:::answer 3
**What does one do when nothing fits?** Answer for the last time. Which of your answers depend on the squares, and which on the set in which you look?
:::

# Your turn
@ Where is the right angle?

In each of the four problems there is a space, and there are things in it that are perpendicular. When you have found them, the calculation is short.

## Four problems

:::try symmetric
**A table and its reflection.** A table with $n$ rows and $n$ columns has the entry $a_{ij}$ in row $i$ and column $j$. It should be symmetrical, $a_{ij} = a_{ji}$, but because of small mistakes it is not. Which symmetrical table is nearest to it, if one adds the squares of all changes?
+++ A hint
Which tables are perpendicular to all symmetrical ones?
+++ Ours
The one with the entries $\frac{a_{ij} + a_{ji}}2$. What is left has the entries $d_{ij} = \frac{a_{ij} - a_{ji}}2$, with $d_{ij} = -d_{ji}$ and $d_{ii} = 0$. For a symmetrical table $s$ the terms $s_{ij}d_{ij}$ and $s_{ji}d_{ji}$ cancel in the product. So the rest is perpendicular to all symmetrical tables.
:::

:::try sums
**Rows and columns to zero.** Given a table with $m$ rows and $n$ columns, find the nearest one in which every row and every column has the sum $0$.
+++ A hint
A table that is the same in each row, or the same in each column, is perpendicular to all tables of the wanted kind.
+++ Ours
Subtract from each entry the average of its row and the average of its column, and add the average $g$ of the whole table. In the row $i$ with the average $r_i$ the new average is $r_i - r_i - g + g = 0$, as the average of all column averages is $g$. For the columns it is the same.

What was taken away has the entries $r_i + c_j - g$. Multiply it by a table $t$ with the sums $0$, entry by entry, and add. The part with $r_i$ gives in each row $r_i$ times the sum of the row, so $0$, and the part with $c_j$ in each column. The part with $g$ gives $0$ as well. So what was taken away is perpendicular to all tables of the wanted kind, and by the law of the right angle the result is the nearest.
:::

:::try pairs
**Everybody with everybody.** $n$ places are to get heights. For each pair somebody has measured by how much $i$ lies higher than $j$, with the result $d_{ij}$, where $d_{ji} = -d_{ij}$ and $d_{ii} = 0$. The numbers contradict each other. Which heights are the best, in the sense of squares, if the average of all heights is to be $0$?
+++ A hint
Balance at the place $i$.
+++ Ours
Let $h_i$ be the heights. Balance at $i$ says that the sum over all $j$ of $d_{ij} - (h_i - h_j)$ is $0$. The sum of all $h_j$ is $0$, so this is $\sum_j d_{ij} - n\,h_i = 0$. So $h_i = \frac1n\sum_j d_{ij}$: the average of what one has measured from $i$, where $d_{ii} = 0$ is counted too.

These numbers have the sum $0$, since $d_{ij}$ and $d_{ji}$ cancel. So the balance holds everywhere, and by the law they are the best.
:::

:::try ten
**Almost superfluous.** How well can $x^{10}$ be replaced on the interval from $0$ to $1$ by a polynomial of degree at most $9$? Give the distance.
+++ Ours
By the law on the missing power with $m = 10$ and the exponents $0, 1, \dots, 9$ the distance is
$$\frac1{\sqrt{21}} \cdot \frac{10 \cdot 9 \cdots 1}{11 \cdot 12 \cdots 20} = \frac1{\sqrt{21}} \cdot \frac{(10!)^2}{20!} = \frac1{\sqrt{21} \cdot 184756} .$$
That is about $0.0000012$. So on this interval $x^{10}$ is almost a combination of the lower powers. Whoever calculates with the powers $1, x, \dots, x^{10}$ on this interval calculates with arrows that lie almost in one space of ten dimensions, and small mistakes of rounding become very large. So in practice one takes perpendicular polynomials.
:::

## Still open

**How near can one come quickly?** For grids in many dimensions one does not ask for the nearest point any more, but for one that is not much farther away. Manuscripts of 2026 show that even this is as hard as the exact problem, if the factor is to stay well below $\sqrt n$ in $n$ dimensions. But suppose that one is content with a point that is at most $n$ times as far away as the nearest. Is there a quick method that always finds one? Nobody knows one, and nobody has shown that there is none. The security of the new methods for secrets depends on questions of this kind.

**One nearest point for everybody.** In the plane, take a set such that *every* point of the plane has exactly one nearest point in it. Then the set contains with two points always the whole segment between them. The same holds in every finite dimension. For lists of infinitely many numbers with a finite sum of squares, Nikolai Efimov, Sergei Stechkin and Victor Klee asked whether it holds too, and for decades nobody knew. In December 2026 Ilia Bardamov and Yury Skvortsov published a manuscript in which they construct a set with a hollow: every point has exactly one nearest point in it, and still it does not contain all segments. They also wrote the proof in a formal language, and they report that two different programs have checked it. As far as we know, no expert has yet published a review of the written proof.

:::ours
**Our answer.** If nothing fits, one takes the nearest thing that does. For this one has to say two things: in which set one is looking, and how one measures distance.

If the set is a subspace, and one measures with squares, then the nearest point is recognised by a *right angle*. What is left over is perpendicular to everything that was allowed. This is one sentence with a proof of three lines, and it answers very different questions. On the hill the mistakes flow like water. The electric current finds the least heat without knowing of it. A picture is put together from its sums. The average is a nearest point, and so is the best guess of somebody who knows only a part. For powers of $x$ one gets a formula, and from the formula one sees that the primes are enough and the squares are not.

In a subspace of finite dimension there is always exactly one nearest point. In infinite dimension one needs a subspace without holes to be sure of it. If one measures in another way, there may be several nearest points, and gross mistakes have less weight or more. If the set consists of separate points, the right angle does not help any more, and one of the easiest problems becomes one of the hardest.

And what is left over is not rubbish. It is a list too, and it says what the allowed things could not say.
:::
