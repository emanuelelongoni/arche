title: The price of a turn
question: Which turns can live together?
design: rotations
needs: angles and triangles, cosine, complex numbers, the inner product and the cross product; tables of numbers modulo 5 in one problem at the end
colour: #00699e
form: chapters

# Two pins
@ What do two turns make?

Lay a sheet of paper on a board and push a pin through both. Now the sheet can turn, and nothing else. Give it a third of a full turn, and a third again, and a third again, and it lies as it lay before. One pin is a quiet thing.

Now make a second hole in the board, and use the pins by turns: a third about the first, then take the pin out, put it into the second place, a third about that one, back to the first. Before you begin, make a dot on the sheet. Where can the dot get to?

:::piece pins
:::

*Choose a turn for each pin, and go on until you see what will happen.* With a third and a third the places of the dot make a neat pattern, and no new place ever falls between the old ones. With a fifth and a fifth they do not stop. Each round puts new places between the old ones, until the paper is covered with dust.

:::try observe
Which pairs stay neat, and which turn to dust? Go through the parts of a full turn from a half to an eighth, and make a table. Can you say a rule?
+++ A hint
Some parts fail with every partner. Set them aside first. Then look at the pairs made of what is left.
+++ Ours
A fifth, a seventh and an eighth turn to dust with every partner. Among a half, a third, a quarter and a sixth there are also bad pairs: a third with a quarter, and a quarter with a sixth. The neat ones are
- a half and a quarter, in any combination, also each with itself,
- a half, a third and a sixth, in any combination.

A half with a half is neat in its own way. The dot stays on two lines and runs off along them.

This is what one sees. The eye cannot be sure of dust, and still less that something will stay neat for ever.
:::

So some turns can live together and others cannot. The distance between the pins cannot matter: look at the board through a magnifying glass, and the distance grows while the pattern stays the same. All that is given is two fractions. And yet $\frac15$ refuses company, and $\frac13$ and $\frac14$ are good neighbours of $\frac12$ and not of each other.

:::answer 0
A first answer, however rough. **Which turns can live together?**
:::

## A turn is two mirrors

To know what two turns do together, one has to put them together, and with turns that is awkward. With mirrors it is easy, and every turn is made of mirrors.

:::piece mirrors
:::

*Turn the two mirrors together, and watch the last flag.* The flag in the middle moves about, and the last one stays where it is.

:::law Two mirrors
Let two lines cross at $P$, and let the angle from the first to the second be $\alpha$. The reflection in the first line, followed by the reflection in the second, is the turn about $P$ by $2\alpha$.
If the lines are parallel at the distance $d$, the two reflections make a shift by $2d$, at a right angle to the lines.
:::

*Proof.* Measure directions from $P$ by angles. The reflection in a line with the direction $a$ sends the direction $x$ to $2a - x$. The reflection in the direction $b$ then gives $2b - (2a - x) = x + 2(b - a)$. Distances from $P$ do not change. So it is a turn by $2(b - a) = 2\alpha$. For parallel lines do the same with positions on a line across them: $2b - (2a - x) = x + 2(b - a)$, and this is a shift. $\square$

The law can be read backwards, and then it gives us freedom. *A turn about $P$ by $2\alpha$ is two mirrors, and one of the two may be any line through $P$ that we like.* Only the angle to the other is prescribed.

:::try third
A turn by $2\alpha$ about $A$ is followed by a turn by $2\beta$ about $B$, both against the clock, with $\alpha$ and $\beta$ between $0°$ and $180°$. What do they make together? Use your freedom well.
+++ A hint
Four mirrors, one after the other. Could you choose them so that two of them cancel?
+++ Another hint
There is one line that passes through both $A$ and $B$. Let it be the second mirror of the first turn and the first mirror of the second.
+++ Ours
Let the first turn be the mirrors $a$ and $AB$, and let the second be the mirrors $AB$ and $b$. In the middle the mirror $AB$ is used twice, and that does nothing. What is left is $a$, then $b$.

The line $a$ passes through $A$ at the angle $\alpha$ to $AB$, and $b$ passes through $B$ at the angle $\beta$ to $AB$. If $\alpha + \beta$ is not $180°$, they cross at a point $C$. The angle from $a$ to $b$ is $\alpha + \beta$, so together one has *a turn about $C$ by $2\alpha + 2\beta$*. If $\alpha + \beta = 180°$, then $a$ and $b$ are parallel, and one has a *shift*. It is not nothing, because $a$ passes through $A$, and $b$ is another line, through $B$.
:::

So the angles of the turns add, and a new centre appears, at the third corner of a triangle. If the angles at $A$ and $B$ are $\alpha$ and $\beta$ and add up to less than $180°$, the angle at $C$ is $\gamma = 180° - \alpha - \beta$. To turn about $C$ by $2\alpha + 2\beta$ is the same as to turn back by $2\gamma$. In other words:

:::law Three turns that do nothing
Let a triangle have the angles $\alpha$, $\beta$, $\gamma$ at its corners $A$, $B$, $C$, named in the direction of the clock. The turns against the clock by $2\alpha$ about $A$, then by $2\beta$ about $B$, then by $2\gamma$ about $C$ make nothing at all.
:::

:::try whole
Two turns, by $\frac1p$ of a full turn and by $\frac1q$, may make a third by a neat fraction backwards, $\frac1r$. What must be true of $p$, $q$ and $r$? Find all whole numbers that fit.
+++ A hint
Turns by $\frac1p$, $\frac1q$ and $\frac1r$ belong to a triangle with *half* of these angles.
+++ Ours
The angles of the triangle are $\frac{180°}p$, $\frac{180°}q$, $\frac{180°}r$, and they add up to $180°$. So
$$\frac1p + \frac1q + \frac1r = 1 .$$
Let $p$ be the smallest. It is not more than $3$, since otherwise the sum would be at most $\frac34$. For $p = 3$ all three are $3$. For $p = 2$ we need $\frac1q + \frac1r = \frac12$, that is, $(q - 2)(r - 2) = 4$. This gives $4, 4$ or $3, 6$. So the triples are
$$(3, 3, 3), \quad (2, 4, 4), \quad (2, 3, 6) .$$
These are exactly the numbers from the neat patterns. Is it more than a coincidence? A triangle shows only what two turns make at once, and not what happens after a thousand of them.
:::

# Dust
@ When does the paper stay neat?

Let us say exactly what “neat” means. Take some turns, and collect all motions that one can make out of them, by doing one after the other and by undoing. Such a collection, in which one can always go on and always go back, is called a *group*. The dots on the board are the places to which the group carries one point.

A group of motions is **tidy** if for every point and every distance only finitely many of its motions move the point by at most this distance. In dust there are infinitely many.

About one single pin, a turn by $\frac1m$ makes a tidy group for every $m$, with $m$ motions. A turn by an angle that is no fraction of a full turn makes infinitely many motions, and all of them leave the pin where it is. So that group is not tidy. *In a tidy group, the turns about one centre are finitely many. They are all the multiples of the smallest one, and this is $\frac1m$ of a full turn.* For if a turn were not a multiple of the smallest, then after some small turns backwards a turn would be left that is smaller still. We call $m$ the *order* of the centre.

## A shift is hidden there

:::try hidden
Let $g$ be a turn about $P$ and $h$ a turn about another point $Q$, neither of them nothing. Undo $h$, undo $g$, then do $h$, then do $g$. The pins come back to where they were. Does the sheet? Show that it has been shifted, and that the shift is not zero.
+++ A hint
How much has the sheet been turned in all? What kind of motion does not turn anything?
+++ Another hint
If the four moves did nothing, then “$h$, then $g$” would be the same as “$g$, then $h$”. Ask where these two send the point $P$.
+++ Ours
The angles add, and here they cancel. So the four moves together do not turn the sheet, and they are a shift.

Suppose that the shift is zero. Then $h$ followed by $g$ is the same as $g$ followed by $h$. Apply both to $P$. The second gives $h(P)$, because $g$ leaves $P$ where it is. The first gives $g(h(P))$. So $g$ does not move the point $h(P)$. But $g$ moves every point except $P$, so $h(P) = P$. And $h$ moves every point except $Q$. So $P = Q$, which we excluded.
:::

Nobody put a shift on the board. Two turns about different centres bring it with them.

And one shift brings others. Let $v$ be an arrow by which the group shifts the paper, and let $g$ be a turn in the group. Undo $g$, shift by $v$, do $g$. This is a shift again, by the arrow that one gets when $g$ turns $v$. We write $gv$ for it. *So if the shift by $v$ is in the group, the shift by $gv$ is there too.* The turns act on the arrows of the shifts.

## The shortest arrow

:::try shortest
Show that in a tidy group with two centres there is a *shortest* shift, among those that are not zero.
+++ Ours
There is a shift by some $v \neq 0$. By the definition of tidy, only finitely many motions of the group move a given point by at most $|v|$. So there are only finitely many shifts that are not longer than $v$, and one of them is the shortest.
:::

This is where dust betrays itself. Take five arrows from one point, each turned by a fifth from the last, and suppose that they are shortest. Now build something from them.

:::piece star
:::

:::try five
Show that no centre in a tidy group with two centres has the order $5$, and none has an order larger than $6$.
+++ A hint
Let $v$ be a shortest shift and $g$ the turn by $\frac1m$. Combine $v$ with some of its turned copies, and be shorter than $v$.
+++ Another hint
For $m > 6$ look at the arrow from the tip of $v$ to the tip of $gv$. For $m = 5$ this is too long. Add two arrows that point nearly in opposite directions.
+++ Ours
*For $m > 6$.* The arrows $v$ and $gv$ make an angle of less than $60°$. So the arrow $gv - v$ between their tips is shorter than they are: its length is $2|v|\sin\frac{180°}m$, and this is less than $|v|$. It is not zero, and it belongs to a shift of the group. So $v$ was not a shortest one.

*For $m = 5$.* The arrows $v$ and $ggv$ make an angle of $144°$. The length of their sum is $2|v|\cos 72° = 0.618\dots|v|$. Again it is not zero and too short.

For $m = 6$ the first arrow has exactly the length of $v$, and nothing is wrong. For $m = 2, 3, 4$ one gets nothing shorter either.
:::

:::law Only four orders
In a tidy group of motions of the plane that has turns about two different centres, each centre has the order $2$, $3$, $4$ or $6$.
:::

So a fifth, a seventh and an eighth refuse company for one reason. They make from every shift a shorter one, and from this a shorter one still, and the arrows shrink to dust.

## Both pins

Now our table can be proved, and for all time.

:::law Two pins
Turn a sheet by $\frac1m$ about one pin and by $\frac1n$ about another, with $m, n \ge 2$. The group is tidy exactly if $m$ and $n$ are both among $2, 4$, or both among $2, 3, 6$. The distance of the pins does not matter.
:::

:::try badpairs
Prove one half: the pairs that are not on the list are not tidy.
+++ A hint
By the last law only $2, 3, 4, 6$ are possible. Which pairs remain to be excluded? What is the angle of the two turns together?
+++ Ours
What remains is $4$ with $3$, and $4$ with $6$. A quarter and a third make $\frac7{12}$ of a full turn. A quarter and a sixth make $\frac5{12}$. This is a turn about some point, since it is not a whole number of full turns. If one does it five times, or seven times, it is a turn by $\frac{35}{12}$, that is, by $\frac{11}{12}$, or $\frac1{12}$ backwards. So the order of this centre is a multiple of $12$. In a tidy group with two centres that cannot be.
:::

:::try goodpairs
Now the other half. The pairs on the list are tidy, however long one goes on. Write the points of the plane as complex numbers, with one pin at $0$ and the other at $1$.
+++ A hint
The turn by a quarter about $0$ is $x \mapsto ix$. What is the turn about $1$? What does every motion look like that one can make of these?
+++ Another hint
Let $x \mapsto i^k x + b$ be such a motion. What kind of number is $b$? For the other list replace $i$ by the number $\omega$ with $\omega^6 = 1$ that stands a sixth of a full turn from $1$, and calculate $\omega^2$.
+++ Ours
*Orders $2$ and $4$.* The turns about $0$ are $x \mapsto ix$ or $x \mapsto -x$. The turns about $1$ are $x \mapsto i(x - 1) + 1$ or $x \mapsto -x + 2$. All have the form $x \mapsto i^k x + b$ where $b = r + si$ with whole numbers $r$ and $s$. If one does two such motions one after the other, or undoes one, it has this form again. So the whole group is made of such motions. The numbers $r + si$ are the crossings of squared paper. A motion that moves $x$ by at most $R$ has $|(i^k - 1)x + b| \le R$. For each of the four $k$ this puts $b$ into some disc, and there are only finitely many crossings in a disc.

*Orders $2$, $3$ and $6$.* The same, with $\omega$ in place of $i$. The numbers $r + s\omega$ are the crossings of a net of triangles. Products stay in the net, because $\omega^2 = \omega - 1$.
:::

So every group made by two pins lives on squared paper or on triangle paper, or it is dust. *There is nothing in between.*

Look also at what the group had to become. If one of the turns is not a half turn, then $v$ and its turned copy $gv$ point in two different directions, and the group shifts the paper in both. The pattern goes on over the whole plane, like a wallpaper. Two half turns alone give shifts in one direction only, and this is the pattern that ran off along two lines.

:::read R:dev.geo.motions.centre.impossible-brooch | Which groups can a figure in the plane have?
A customer orders a brooch that can be turned about two points, and the jeweller answers that it would be larger than the earth. Open it to see what is left when no shift is allowed at all.
:::

:::answer 1
On paper you can now decide for any two pins. **Which turns can live together?** What have the fractions to do with it, and what forced the matter?
:::

# No room
@ What happens where one cannot go away?

Everything on paper came from the shift, and the shift needs a plane that has no end. So put the pins into a ball. Hold it in your hands, turn it about one axis, then about another. A ball has no far away. What takes the place of the shift?

First, two turns of a ball make a turn. The proof is the one from paper, with planes through the centre of the ball for mirrors, and circles on the ball in place of lines. Two such planes always meet in an axis, unless they are equal. *So there are no shifts here, and every motion that we can make is a turn about some axis, or nothing.*

And tidy is a stronger word now. No motion moves a point by more than half the way round, so a tidy group of turns of the ball has only *finitely many* motions. Can we find them all?

Each turn that is not nothing leaves exactly two points of the ball where they are, the two ends of its axis. Call a point a *pole* of the group if some turn of the group, other than nothing, leaves it alone.

:::piece poles
:::

:::try marks
A cube has $24$ turns that bring it back to its place, with “nothing” counted. How many poles are there on the ball around it? Count also for a brick with three different sides, which has $4$ turns, and for a pyramid over a square, which has $4$ too. Do you see a rule?
+++ A hint
Over the cube there are poles over the middles of the faces, over the corners, and over the middles of the edges.
+++ Ours
The cube has $6 + 8 + 12 = 26$ poles and $24$ turns. The brick has $6$ poles and $4$ turns. That is two more in both cases. But the pyramid has $2$ poles, top and bottom, and $4$ turns, two fewer. For the pyramid something is different: it has only one axis.
:::

## Counting twice

Two poles are of one *kind* if a turn of the group carries one to the other. So the corners of the cube are one kind, and the middles of the faces are another. The turns about a pole make a group with $m$ members, the *order* of the pole, as on paper. If $g$ carries the pole $p$ to $q$, then to each turn $t$ about $p$ belongs the turn “undo $g$, do $t$, do $g$” about $q$. So poles of one kind have the same order.

:::try kinds
Let the group have $N$ motions. Show that there are exactly $\frac Nm$ poles of the same kind as a pole $p$ of order $m$.
+++ A hint
Each of the $N$ motions carries $p$ somewhere. How many of them carry it to the same place $q$?
+++ Ours
If $g$ carries $p$ to $q$, then so does each motion “$t$, then $g$”, where $t$ is one of the $m$ turns about $p$. And there are no others, for if $g'$ does it too, then “$g'$, then undo $g$” leaves $p$ alone, and is one of the $t$. So each place is reached by exactly $m$ motions, and there are $\frac Nm$ places.
:::

For the cube it is $\frac{24}4 = 6$, $\frac{24}3 = 8$ and $\frac{24}2 = 12$.

:::try pairs
Now count all pairs of a pole and a turn that leaves it alone, without the motion “nothing”. Do it once turn by turn, and once pole by pole. What do you get if you divide by $N$?
+++ Ours
*Turn by turn.* There are $N - 1$ turns other than nothing, and each has two poles. So there are $2(N - 1)$ pairs.

*Pole by pole.* A pole of order $m$ is left alone by $m - 1$ turns other than nothing. There are $\frac Nm$ poles of its kind. So this kind gives $\frac Nm(m - 1) = N\left(1 - \frac1m\right)$ pairs.

Add over all kinds, and divide by $N$. If the kinds have the orders $m_1, \dots, m_k$, then
$$\left(1 - \frac1{m_1}\right) + \dots + \left(1 - \frac1{m_k}\right) = 2 - \frac2N .$$
:::

Let us call $1 - \frac1m$ the **price** of a kind of order $m$. A half turn costs $\frac12$, a third $\frac23$, a quarter $\frac34$. The higher the order, the dearer it is, but nothing ever costs a whole $1$.

:::law The price on a ball
Let a finite group of turns of a ball have $N \ge 2$ motions. Take one pole of each kind. The prices $1 - \frac1m$ of these poles add up to $2 - \frac2N$.
:::

So there is a budget of $2$, and it is never quite spent. The more motions, the less is left. Consider what the equation asks: whole numbers $m_1, \dots, m_k$, each at least $2$, and a whole number $N$. That is all, and only few numbers satisfy it.

:::try solve
Find all solutions.
+++ A hint
Each price is at least $\frac12$ and less than $1$. How many kinds can there be?
+++ Another hint
For three kinds write the equation as $\frac1p + \frac1q + \frac1r = 1 + \frac2N$. Can the smallest of the three be $3$?
+++ Ours
The sum is at least $1$, because $N \ge 2$, and it is less than $2$. One kind would be too cheap, and four would cost at least $2$. So there are two kinds or three.

*Two kinds.* $\frac1{m_1} + \frac1{m_2} = \frac2N$. The turns about one pole are part of the group, so $m_1, m_2 \le N$ and each fraction is at least $\frac1N$. So both orders are $N$. All motions are turns about one axis.

*Three kinds, $p \le q \le r$.* The sum $\frac1p + \frac1q + \frac1r$ has to be more than $1$. So $p = 2$, and $\frac1q + \frac1r > \frac12$. If $q = 2$, then $r$ can be anything, and $N = 2r$. If $q = 3$, then $r$ is $3$, $4$ or $5$, and $N$ is $12$, $24$ or $60$. If $q \ge 4$, the sum is at most $\frac12$.
$$\begin{array}{l|l|l} \text{orders} & \text{motions} & \text{poles of each kind}\\ \hline n,\ n & n & 1 + 1\\ 2,\ 2,\ n & 2n & n + n + 2\\ 2,\ 3,\ 3 & 12 & 6 + 4 + 4\\ 2,\ 3,\ 4 & 24 & 12 + 8 + 6\\ 2,\ 3,\ 5 & 60 & 30 + 20 + 12 \end{array}$$
:::

The first line is the pyramid, and the second a prism, a brick for $n = 2$. The tetrahedron is $2, 3, 3$, and the cube is $2, 3, 4$. For the last line we have nothing to show. The equation says that such a group, if there is one, has sixty motions and poles of the orders $2$, $3$ and $5$. *Whether there is one, it does not say.*

:::read R:dev.geo.motions.solids.three-pentagons | Which regular solids are there, and why no others?
There the same numbers come out of cardboard. A gap at one corner tells how many corners the whole solid must have.
:::

The rule about the two extra poles is explained too. With three kinds there are $\frac Np + \frac Nq + \frac Nr = N + 2$ poles, and with two kinds there are $2$. But why *two*? Where does the $2$ in the budget come from? In our count it came from the two ends of an axis. Is that the whole reason?

# How far apart?
@ Where on the ball may the second pin stand?

On paper the distance between the pins did not matter. One can enlarge paper. Nobody can enlarge a ball and have the same ball. So here the question makes sense: *you want to turn a ball by a third about one axis and by a third about another. How far apart must the pins stand?* We measure the distance between two pins by the angle between them, seen from the middle of the ball.

:::piece hunt
:::

*Search for the distances at which the ball stays tidy.* Nearly everywhere it is dust. There are a few places where it is suddenly quiet. For two thirds you will find $70.5°$, and with luck also $41.8°$.

To understand these numbers we need to calculate what two turns of a ball make together. On paper the angles simply added. Here they do not.

:::law The third turn
Let a turn of a ball by $2\alpha$ about the pin $a$ be followed by a turn by $2\beta$ about the pin $b$, both against the clock when one looks at the pin from outside. Let the pins be at the distance $d$. Together they are a turn by $2\gamma$ with
$$\cos\gamma = \cos\alpha\cos\beta - \sin\alpha\sin\beta\cos d .$$
:::

If the pins are very close together, $\cos d$ is nearly $1$, and the right side is nearly $\cos(\alpha + \beta)$. The angles add. A small piece of a ball is nearly flat, and there the ball behaves like paper.

:::try cosine
Prove it with mirrors. A mirror is now a plane through the middle of the ball. Describe it by an arrow of length $1$ that stands at a right angle to it.
+++ A hint
As on paper, let the plane through both pins be the second mirror of the first turn and the first mirror of the second. Let the three mirrors have the arrows $m$, $n$, $k$. How does one read the angle between two mirrors from their arrows?
+++ Another hint
You know $m \cdot n = \cos\alpha$ and $n \cdot k = \cos\beta$, and you want $m \cdot k$. The arrow $m \times n$ points along the first axis. Split $m$ and $k$ into a part along $n$ and a part across it.
+++ Ours
The turn by $2\alpha$ about $a$ is made of two mirrors at the angle $\alpha$. So we can choose their arrows such that $m \cdot n = \cos\alpha$ and $m \times n = \sin\alpha\, a =: A$. Likewise $n \cdot k = \cos\beta$ and $n \times k = \sin\beta\, b =: B$. Together only the mirrors $m$ and $k$ remain, and $m \cdot k = \cos\gamma$.

Write $m = \cos\alpha\, n + m'$ and $k = \cos\beta\, n + k'$, where $m'$ and $k'$ are at right angles to $n$. Then $A = m' \times n$ and $B = n \times k'$. So $m'$ is $A$ turned about $n$ by $90°$, and $k'$ is $B$ turned about $n$ by $90°$ the other way. Therefore $m' = n \times A$ and $k' = -\,n \times B$. Turning both by $90°$ does not change an inner product, so $m' \cdot k' = -A \cdot B$, and
$$\cos\gamma = m \cdot k = \cos\alpha\cos\beta - A \cdot B .$$
As $A \cdot B = \sin\alpha\sin\beta\cos d$, this is the claim.
:::

:::try distances
Two pins, each for a third of a full turn, at a distance $d$ between $0°$ and $180°$. For which $d$ can the group be tidy? Use the table of all solutions: which groups have two different axes of order $3$, and which orders occur in them?
+++ A hint
Here $\alpha = \beta = 60°$, so $\cos\gamma = \frac14 - \frac34\cos d$. The third turn must have an order of at most $5$. That leaves few values for $\cos\gamma$.
+++ Another hint
There is a second condition for free. Turn backwards about the second pin. This is a turn by a third forwards about the opposite point, which is at the distance $180° - d$. So $\cos\gamma' = \frac14 + \frac34\cos d$ must be such a value too. What is the sum of the two?
+++ Ours
In the groups with the orders $n, n$ and $2, 2, n$ there is only one axis of an order above $2$. So the group is one of the last three, and all its orders are at most $5$. Then $\gamma$ is a multiple of $\frac{180°}2$, $\frac{180°}3$, $\frac{180°}4$ or $\frac{180°}5$, and $\cos\gamma$ is, up to the sign, one of
$$0,\quad \tfrac12,\quad 0.707\dots,\quad \cos 36° = 0.809\dots,\quad \cos 72° = 0.309\dots,\quad 1 .$$
The same is true of $\cos\gamma'$, and $\cos\gamma + \cos\gamma' = \frac12$. As $-1 < \cos d < 1$, both lie strictly between $-\frac12$ and $1$. Which two of the values have the sum $\frac12$? Only $0$ and $\frac12$, and also $\cos 36°$ and $-\cos 72°$, whose sum is exactly $\frac12$. So
$$\cos d = \pm\tfrac13 \quad\text{or}\quad \cos d = \pm\tfrac{\sqrt5}3 .$$
These are the distances $70.5°$ and $109.5°$, $41.8°$ and $138.2°$. *Out of all distances only four are possible.*
:::

The first two are at home in the cube: its long diagonals make an angle of $70.5°$. But who makes $41.8°$? The five in $\cos 36°$ gives it away. It has to be the group that we have not seen.

## Twelve points

Suppose that there is a tidy group with the orders $2, 3, 5$ and sixty motions. Then it has $\frac{60}5 = 12$ poles of order $5$. We know nothing else. *Where are they?*

:::piece rings
:::

:::try twelve
Let $u$ be one of the twelve. Its opposite point $-u$ is left alone by the same turns, so it is one of the twelve too. Show that the other ten stand in two rings of five, one at some height $h$ above the equator, the other at $-h$. (Put $u$ at the top, and take $1$ as the radius of the ball.) Then find $h$.
+++ A hint
The five turns about $u$ carry the ten to one another. For the height: the group carries each of the twelve to each other one. So every one of them sees the same picture as $u$ does. What is the inner product of any two of them?
+++ Another hint
Two points of a ring that are neighbours have the inner product $h^2 + (1 - h^2)\cos 72°$. Two that are not neighbours have $h^2 + (1 - h^2)\cos 144°$. Which values may these take?
+++ Ours
A turn by a fifth about $u$ moves each of the ten. So they come in two rings of five, each a regular pentagon at some height. If $x$ belongs to a ring, then $-x$ is one of the ten. It is not in the same ring, because a turn about $u$ that carries $x$ to $-x$ is a half turn, and no multiple of a fifth is. So the rings are opposite to each other, at the heights $h$ and $-h$, with $h \ge 0$.

The inner product of $u$ with a point is the height of this point. So $u$ has the inner product $h$ with five of the ten and $-h$ with the others. The group carries $u$ to any of the twelve and does not change inner products. So *any two of the twelve that are not equal or opposite have the inner product $h$ or $-h$.*

Apply this inside the ring. The two numbers $h^2 + (1 - h^2)\cos 72°$ and $h^2 + (1 - h^2)\cos 144°$ are different, so one of them is $h$ and the other is $-h$, and their sum is $0$. Five arrows from the middle of a pentagon to its corners add up to zero, so $1 + 2\cos 72° + 2\cos 144° = 0$. This gives
$$0 = 2h^2 + (1 - h^2)\left(\cos 72° + \cos 144°\right) = 2h^2 - \tfrac12(1 - h^2), \qquad 5h^2 = 1 .$$
:::

So $h = \frac1{\sqrt5}$, and there was no choice at all. Out of “orders $2$, $3$, $5$” come twelve points of the ball, each in its place, up to turning the ball as a whole. *If there is such a group, it is the group of all turns that carry these twelve points to themselves.* For a turn that does so is known as soon as one knows where $u$ goes and where one neighbour of $u$ goes, and there are at most $12 \cdot 5 = 60$ possibilities. The sixty motions of the group are already so many.

Now nobody has to be believed any more, for one can check whether the points do what they should.

:::try exists
Take $u$, a regular pentagon at the height $\frac1{\sqrt5}$, and the six opposite points. Show that the turn by a fifth about *each* of the twelve carries the twelve to themselves.
+++ A hint
Calculate the inner products in the ring. You may use $\cos 72° = \frac{\sqrt5 - 1}4$ and $\cos 144° = -\frac{\sqrt5 + 1}4$.
+++ Another hint
Let $v$ be any of the twelve. How many of the others have the inner product $h$ with $v$? They lie on a circle around $v$. What are the angles between them on this circle?
+++ Ours
With $h^2 = \frac15$ we get $\frac15 + \frac45 \cdot \frac{\sqrt5 - 1}4 = \frac{\sqrt5}5 = h$ for neighbours and $\frac15 - \frac45 \cdot \frac{\sqrt5 + 1}4 = -h$ for the others. So any two of the twelve that are not equal or opposite have the inner product $h$ or $-h$.

Let $v$ be one of the twelve. The ten that are not $v$ or $-v$ form five opposite pairs, and in each pair one point has the inner product $h$ with $v$ and the other $-h$. So exactly five lie on the circle at the height $h$ around $v$. No two of these are opposite, so their inner products are $h$ or $-h$ again. By the same formula as in the ring, two of them are $72°$ or $144°$ apart on this circle. Five points on a circle with only such distances are a regular pentagon. So the turn by a fifth about $v$ carries the five to themselves, and the five opposite points as well.
:::

The turns that keep the twelve points form a finite group, with axes of order $5$ in six directions. It cannot be one of the first four lines of the table. *So it is the last one, and it exists.* The twelve points are the corners of an icosahedron. The numbers $2$, $3$, $5$ leave no other possibility.

And the distance $41.8°$ is explained. The middles of two triangles that share an edge are that far apart. One can calculate it from the inner products $\pm h$ alone, and $\frac{\sqrt5}3$ comes out.

:::try others
Do the same for the other lines of the table. Where must the poles be?
+++ A hint
For $2, 3, 4$ look at the six poles of order $4$. For $2, 3, 3$ take the four poles of one kind of order $3$, and look at their sum. For $2, 2, n$ look at two half turns.
+++ Ours
*Orders $2, 3, 4$.* There are six poles of order $4$. With $u$ also $-u$ is one, and the other four form one ring of four around $u$. With $x$ also $-x$ is in the ring, so its height is $0$. So the six are the corners of an octahedron. At most $6 \cdot 4 = 24$ turns keep it, and the group has as many. The middles of the faces of a cube are such points.

*Orders $2, 3, 3$.* One kind of order $3$ has four poles. The turns about one of them, $u$, carry the three others round in a ring at some height $h$. The sum of the four arrows is left alone by the whole group, which has several axes, so it is $0$. Its height over the equator of $u$ is $1 + 3h$, so $h = -\frac13$. This is a regular tetrahedron, and $4 \cdot 3 = 12$.

*Orders $2, 2, n$ with $n \ge 3$.* There are two poles of order $n$, and they are opposite. The $n$ motions that do not leave them alone exchange them, so these are half turns about axes on the equator. Two of them make a turn about the poles by twice the angle between their axes. So the axes stand at multiples of $\frac{180°}n$. This is a prism.

*Orders $2, 2, 2$.* The motions are nothing and three half turns, and any two make the third. By our formula with $\alpha = \beta = \gamma = 90°$ we get $\cos d = 0$. So the axes stand at right angles. This is a brick.
:::

:::law All tidy groups of a ball
A tidy group of turns of a ball consists of the $n$ turns about one axis by multiples of $\frac1n$ of a full turn, as for a pyramid, or of the turns of a prism, a brick, a regular tetrahedron, a cube or an icosahedron. The orders of its poles determine it, up to turning the ball.
:::

## Every turn has two names

Our proof with mirrors has left something lying about that is worth picking up. A turn by $2\alpha$ about $a$ was given by two numbers and arrows: $m \cdot n = \cos\alpha$ and $m \times n = \sin\alpha\, a$. Let us write them together, as the *name* of the turn:
$$(\cos\alpha,\ \sin\alpha\, a) .$$
To put two turns together we calculated the first part of the new name. The second part comes out in the same way. The turn $(s, A)$, followed by $(t, B)$, is
$$(st - A \cdot B,\ \ sB + tA + B \times A) .$$
Olinde Rodrigues published rules for the product of two turns in 1840. William Rowan Hamilton found the same multiplication in 1843 from another side, and called such things *quaternions*. One adds $(s, A)$ and $(t, B)$ part by part, and multiplies them by this rule. Then the rules of school algebra hold, except that the order of the factors matters.

But look at the names again. The arrow of a mirror may point to one side or to the other. Replace $m$ by $-m$. The mirror is the same, the turn is the same, and the name has changed its sign. *Every turn has two names, $(s, A)$ and $(-s, -A)$.*

:::try book
Take a book. Give it a half turn about the axis from left to right, then one about the axis from bottom to top. What is the result? Do the same with names. Then show that one cannot throw away one of the two names for each turn so that the names left over still multiply correctly.
+++ A hint
A half turn has the name $(0, a)$. Multiply it by itself.
+++ Ours
The book has made a half turn about the third axis. With arrows $e_1, e_2, e_3$ of length $1$ along the axes, $(0, e_1)$ followed by $(0, e_2)$ is $(0,\ e_2 \times e_1) = (0, -e_3)$. This is one of the two names of the half turn about the third axis. In the other order one gets $(0, e_3)$, the other name of the same turn.

Suppose that we have kept one name for each turn, and that products of kept names are kept names. A half turn has the names $(0, a)$ and $(0, -a)$. Whichever we have kept, multiplied by itself it gives $(-1, 0)$. A half turn done twice is nothing, so $(-1, 0)$ is the kept name of “nothing”. But nothing followed by nothing is nothing, and $(-1, 0)$ by itself gives $(1, 0)$. So both names of “nothing” would have been kept.
:::

A turn that grows slowly from nothing to a full turn has names that go from $(1, 0)$ to $(-1, 0)$. Only after a second full turn does the name come home. The ball does not notice a difference, and the names do.

:::read R:dev.lin.spectral.orthogonal.two-turns | What does an orthogonal map look like?
Two quarter turns of a ball make a third of a turn. There it is done with matrices, and you see why there must be an axis at all.
:::

:::answer 2
On paper it was the shortest arrow, on a ball it was a budget. **Which turns can live together?** Is there one answer for both? Say it as well as you can.
:::

# The bag
@ Why is it two?

Go back to paper, but with the eyes of the ball. Take endless squared paper, and the group of all turns and shifts that carry it to itself. Let us look for the kinds of centres and add up their prices.

:::try squared
Find all centres of squared paper, sort them into kinds, and add the prices $1 - \frac1m$. Do the same for paper with a net of equal triangles.
+++ A hint
There are centres at the crossings, but also in the middles of the squares and of the sides. Two centres are of one kind only if some motion of the group carries one to the other.
+++ Ours
*Squares.* The crossings have the order $4$, and so have the middles of the squares, but no motion carries a crossing to a middle. The middles of the sides have the order $2$, and they are one kind. The prices are $\frac34 + \frac34 + \frac12 = 2$.

*Triangles.* The crossings have the order $6$, the middles of the triangles $3$, the middles of the sides $2$. The prices are $\frac56 + \frac23 + \frac12 = 2$.
:::

It is exactly $2$, both times. On the ball it was $2 - \frac2N$, and here $N$ is infinite. One would like to say that this is why. But the proof on the ball counted the two ends of an axis, and a turn of the paper has no second end. There must be a better reason for the $2$, one that knows both worlds.

:::piece bag
:::

*Fold the piece of paper and look at what you get.* All places that are the same for the pattern are laid on one another. For each of these four patterns the result is a flat bag with nothing open. The corners of the bag are the kinds of centres.

Every tidy pattern that repeats in two directions can be folded up like this, though the result need not be flat. Counting the angles gives the budget, for all patterns at once.

## Cut out one cell

Let $G$ be a tidy group made of turns and shifts of the plane, with shifts in two different directions. Choose a point $x$ that is not a centre. There is one, because in every disc there are only finitely many centres. (A turn about a centre in the disc moves the middle of the disc by at most twice the radius, and only finitely many motions do so.) The group carries $x$ to many places. Let the *cell* $C$ be the set of all points of the plane that are at least as near to $x$ as to any other of these places.

Between $x$ and another place $gx$ the border runs along the line in the middle, at a right angle. Only the places near to $x$ matter, and there are finitely many. So the cell is a convex polygon. It is bounded, because the shifts put a place $gx$ near every point of the plane. The motions of the group carry it to the cells of the other places, and these fill the plane like tiles.

**The sides are glued in pairs.** Let a side of $C$ border on the cell $gC$. Then “undo $g$” carries this side to another side of $C$, the one where $C$ borders on $g^{-1}C$. For the pattern these two sides are the same, so we glue them. Can a side be its own partner? Only if $g$ and $g^{-1}$ are the same. Then $g$ is a half turn about the middle of the side. In this case we make a new corner in the middle, with the angle $180°$, and glue the two halves to each other. After this the cell has an even number of sides, $2E$, and they become $E$ edges of the bag.

**The corners meet in groups.** Suppose that the corners of the cell become $V$ points of the bag.

:::try corners
Let $y$ be a corner of the cell, and let $m$ be the order of $y$. (If $y$ is not a centre, then $m = 1$.) Show that the angles at all the corners that are glued to $y$ add up to $\frac{360°}m$.
+++ A hint
Look at all cells that meet at $y$, all the way round. Which corner of $C$ does each of them have there?
+++ Ours
The cells $gC$ around $y$ have angles that add up to $360°$. The angle of $gC$ at $y$ is the angle of $C$ at the corner $g^{-1}y$, and this is one of the corners that are glued to $y$. Every such corner appears.

How often does each of them appear? The cells $gC$ and $g'C$ show the same corner if $g^{-1}y = g'^{-1}y$. That means that “undo $g$, then $g'$” leaves $y$ alone, and there are $m$ such motions. So each corner is counted $m$ times, and together they have $\frac{360°}m$.
:::

Every centre of the pattern is on the border of a cell, for if $g$ leaves $y$ alone, then $y$ is as far from $x$ as from $gx$. And a centre is always at a corner. Between two corners of a side only two cells meet. So a centre there has the order $2$, and it is the middle of the side, where we have made a corner. So the points of the bag with $m > 1$ are precisely the kinds of centres.

**Add up the angles.** A polygon with $2E$ corners has the sum of angles $180°\,(2E - 2)$. So
$$\sum \frac{360°}m = 360°\,(E - 1), \qquad\text{that is,}\qquad \sum \frac1m = E - 1,$$
where the sum goes over the $V$ corners of the bag. Subtract from $V$:
$$\sum \left(1 - \frac1m\right) = V - E + 1 .$$
On the left there are the prices, since a corner with $m = 1$ costs nothing. On the right there is a famous number, corners minus edges plus faces, for a net with one face. *The prices know only the shape of the bag.*

:::law The price on paper
Let $G$ be a tidy group of turns and shifts of the plane, with shifts in two directions and at least one centre. Take one centre of each kind. Their prices $1 - \frac1m$ add up to exactly $2$.
:::

:::try exactly
Finish the proof. First show that $V - E + 1$ is at most $2$. So the sum is $1$ or $2$. Then exclude $1$.
+++ A hint
The edges of the bag hang together. How many points can one connect with $E$ edges?
+++ Another hint
Each price is at least $\frac12$ and less than $1$. So what would the kinds be if the sum were $1$? If $c$ is the centre of a half turn, and $s$ is a shift, then the half turn followed by the shift is a half turn about $c + \frac12s$. How many kinds can you make?
+++ Ours
The border of the cell is one closed line, so the $V$ points of the bag are connected by the $E$ edges. With $E$ edges one can connect at most $E + 1$ points. So $V - E + 1 \le 2$. There is a centre, so the sum is a positive whole number.

If it were $1$, there would be exactly two kinds, both of the order $2$. (One kind costs less than $1$, and three cost more.) Then the group would consist of shifts and half turns only. Let $c$ be a centre. The half turns are those about the points $c + \frac12s$, where $s$ is a shift of the group. When are two of these points of one kind? A shift by $t$ moves $c + \frac12s$ to $c + \frac12(s + 2t)$, and the half turn about $c + \frac12t$ moves it to $c + \frac12(2t - s)$. So $s$ and $s'$ give the same kind exactly if they differ by twice a shift.

Let $v$ be a shortest shift, and $w$ a shortest among the shifts that do not lie in the direction of $v$. Then neither $v$ nor $w$ is twice a shift, for half of it would be shorter. And $v - w$ is not twice a shift $t$ either, since $t$ would not have the direction of $v$, and $|t| = \frac12|v - w| < |w|$. So $0$, $v$ and $w$ give three different kinds. This contradicts that there are two. So the sum is $2$.
:::

Now the equation can be solved in a line. With four kinds all prices are $\frac12$. With three kinds $\frac1p + \frac1q + \frac1r = 1$, and this we have solved already, with a triangle.
$$2, 2, 2, 2 \qquad 3, 3, 3 \qquad 4, 4, 2 \qquad 6, 3, 2$$
So there are only the orders $2$, $3$, $4$ and $6$. *We have proved it for the second time, and now by counting angles.* And we learn more: a pattern with a centre of order $6$ always has centres of order $3$ and $2$ as well, whether or not anybody wanted them.

## The same bag for the ball

And the ball? One can cut a cell out of it too, and glue. On a ball the angles of a polygon add up to more than on paper, and it is known how much.

:::try lunes
Draw a triangle on a ball, with arcs of great circles as sides and with the angles $\alpha$, $\beta$, $\gamma$. Let it cover the share $T$ of the whole ball. Show that $\alpha + \beta + \gamma = 180° + 720° \cdot T$.
+++ A hint
Two great circles that cross at the angle $\alpha$ cut the ball like an orange into four pieces. Which share of the ball do the two pieces with the angle $\alpha$ have?
+++ Another hint
Take these double pieces for all three corners. Which parts of the ball do they cover, and how often?
+++ Ours
The double piece with the angle $\alpha$ has the share $\frac{2\alpha}{360°}$ of the ball. The three double pieces for the three corners together cover the whole ball. They cover the triangle three times, and also the opposite triangle, which has the same size. Everything else they cover once. So
$$\frac{2(\alpha + \beta + \gamma)}{360°} = 1 + 2T + 2T .$$
Multiply by $180°$.
:::

The cells of a group with $N$ motions share the ball equally, so each has the share $\frac1N$. A polygon with $2E$ corners consists of $2E - 2$ triangles, so its angles add up to $180°\,(2E - 2) + \frac{720°}N$. Go through the count again with this small extra, and out comes
$$\sum\left(1 - \frac1m\right) = V - E + 1 - \frac2N .$$
Compare with the old equation: here $V - E + 1$ is $2$ as well. *So the $2$ is the same in both worlds.* It does not come from the ends of an axis. It is the number $V - E + F$ of a closed bag, of a ball, and of every solid without a hole. And the part $\frac2N$ is the curvature that the ball had before anybody folded it.

There is a way to say it without a formula. At the corner of a cube three squares meet, and $90°$ are missing to a full turn. At all eight corners together $720°$ are missing. For every closed box without a hole it is $720°$, whatever its shape. When a pattern is folded to a bag, $360°\left(1 - \frac1m\right)$ are missing at a centre of order $m$. *The price is what is missing, measured in full turns, and to close up one has to miss two full turns.* The paper brings nothing with it, so its centres must pay everything. The ball is already round. It brings $\frac2N$, and its centres pay the rest.

# Footprints
@ What do mirrors add?

Somebody has walked through the snow, left, right, left, right. Next to them another walked in step and in the same direction, and another, and so on without end. This pattern has shifts. It has no centre at all. But it has something else: each left foot goes to the next right foot by a reflection *and* half a step forward. Such a motion is called a *glide*.

:::try steps
Is there a line in which the pattern of footprints is its own mirror image? Is there any motion of it, other than nothing, that brings everything back when it is done twice?
+++ A hint
A left foot becomes a right one by every motion that turns the paper over. How far has it come after two such motions?
+++ Ours
Neither. Let $g$ be a motion of the pattern that turns the paper over. It carries left feet to right ones, in the direction in which they walk. Along the row, a left foot and a right foot are half a step apart, or one and a half, or two and a half, forwards or backwards, in every row, since they walk in step. So $g$ moves each point along the row by an odd number of half steps, and doing it twice moves by the same odd number of whole steps. This is never $0$. A mirror done twice would be nothing, so there is no mirror. The motions that do not turn the paper over are here only shifts, and a shift done twice is not nothing either.
:::

So a pattern can use reflections and have no mirror. The *arrows* of this pattern are reflected, and yet no single motion of the group is the reflection. That cannot happen with turns: a motion that turns the arrows is itself a turn, about some centre.

:::read R:dev.grp.products.complement.homomorphic-section | What makes a section a homomorphism?
The footprints are a case of a question about all groups: if one forgets something, does what is left also live inside?
:::

How many patterns are there, if mirrors and glides are allowed? One could go through the four lists and try to add mirrors in all possible ways. It is better to fold again.

## Folding with mirrors

A sheet with a mirror line is folded along this line, and there it stays folded. *A mirror becomes an edge of the folded paper*, like the edge of a napkin. A glide glues one side of the cell to another after turning it over.

Let $G$ be a tidy group of motions of the plane, with shifts in two directions, and now with all kinds of motions. Choose a point $x$ that is moved by every motion except nothing, and cut out its cell as before. The sides are glued in pairs, except those that lie on a mirror. These stay open, and form the borders of the folded paper. Let there be $E$ glued edges and $E'$ border edges, so the cell has $2E + E'$ sides.

:::try half
A border point $y$ lies on $m$ mirrors, with $m \ge 1$. What do the angles at the corners that are glued to $y$ add up to? Then add up all angles, and find the new price for such a point.
+++ A hint
Besides the $m$ mirrors there are $m$ turns that leave $y$ alone, with “nothing” counted. Each corner is counted once for each of these motions.
+++ Another hint
The borders are closed lines. So on them there are as many corners as edges.
+++ Ours
There are $2m$ motions that leave $y$ alone, so the angles add up to $\frac{360°}{2m} = \frac{180°}m$, as one expects between neighbouring mirrors.

Let there be $V$ points inside and $V' = E'$ on the borders. All angles together are $180°\,(2E + E' - 2)$. Divide by $360°$, with one sum over the points inside and one over the points on the borders:
$$\sum_{\text{inside}} \frac1m + \frac12\sum_{\text{border}}\frac1m = E + \tfrac12E' - 1 .$$
Subtract this from $V + \frac12V'$, and add $\frac12V' - \frac12E' = 0$ on the right:
$$\sum_{\text{inside}}\left(1 - \frac1m\right) + \frac12\sum_{\text{border}}\left(1 - \frac1m\right) = (V + V') - (E + E') + 1 .$$
So a corner on the border, where $m$ mirrors meet, costs *half* the price of a centre of order $m$. On the right there is again corners minus edges plus faces.
:::

:::law The price of a folded pattern
Fold a tidy pattern with shifts in two directions. The prices $1 - \frac1m$ of the centres inside and half the prices of the corners on the borders add up to $V - E + F$ of the folded paper.
:::

Now one needs to know which shapes a folded paper can have, and their numbers $V - E + F$. *On trust:* every surface that one gets from a polygon by gluing sides in pairs, while some may stay open, is a ball, with some of the following done to it. The ball has the number $2$.

- *A border.* Cut out a disc. This takes away $1$.
- *A twist.* Cut out a disc, and glue each point of the rim to the point opposite. This takes away $1$.
- *A handle.* This takes away $2$.

So let us put everything on one side. Borders and twists cost $1$, handles cost $2$, centres and corners cost what we know. *And the bill must be exactly $2$.*

:::piece shop
:::

:::try shop
You have $2$ to spend, all of it. A centre of order $m$ costs $1 - \frac1m$, a border or a twist costs $1$, a handle $2$. A corner of order $m$ costs $\frac12\left(1 - \frac1m\right)$, and you can buy it only for a border that you have bought. Find all ways to spend exactly $2$.
+++ A hint
Go in order. Without borders and twists. With one twist. With one border, and then ask how much you spend inside. With two of them.
+++ Another hint
With one border there is $1$ left. Inside you can spend $0$, $\frac12$, $\frac23$, $\frac34$, $\frac56$, $\dots$ or $1$. What is left must be made of halves of prices, so what one needs is twice the rest, as a sum of prices.
+++ Ours
- *Nothing but centres:* $2,2,2,2$, or $3,3,3$, or $4,4,2$, or $6,3,2$. That is $4$.
- *A handle:* it takes everything. That is $1$, the group of shifts alone.
- *One twist* and $1$ for centres: $2, 2$. *Two twists* and nothing else. That is $2$.
- *One border, nothing inside:* the corners must have prices with the sum $2$. So they are $2,2,2,2$, or $3,3,3$, or $4,4,2$, or $6,3,2$ once more. That is $4$.
- *One border, one centre inside:* a centre of order $2$ leaves twice $\frac12$, which is $1$, for corners: $2, 2$. A centre of order $3$ leaves $\frac23$: one corner of order $3$. A centre of order $4$ leaves $\frac12$: one corner of order $2$. A centre of order $6$ leaves $\frac13$, and nothing costs that. Neither does it work for $5$, or beyond $6$. That is $3$.
- *One border, two centres inside:* $2, 2$, and no corner. That is $1$.
- *Two borders*, or *a border and a twist*. That is $2$.

Together there are $4 + 1 + 2 + 4 + 3 + 1 + 2 = 17$.
:::

:::law Seventeen
Tidy patterns that repeat in two directions are of exactly seventeen kinds, if two patterns count as one when their groups differ only in the names of the motions.
:::

That each of the seventeen bills occurs, you can see from the pictures above. *On trust:* two patterns with the same bill are always of the same kind, and two with different bills never are. Evgraf Fedorov carried out the first proof in 1891, and George Pólya found it again in 1924. To read patterns from their folded paper was William Thurston's idea. John Conway spread it, and the *Magic Theorem* that the bill is $2$ is Conway's.

The footprints have bought two twists. In the pattern one sees neither, no centre and no mirror, and still they have spent everything.

:::try kaleidoscope
Three mirrors form a triangle on the table, and you put some coloured glass between them. When do the images in the mirrors fit together, so that a tidy pattern appears and each image is seen only once? Which bills are these?
+++ Ours
At each corner the angle between the mirrors must be $180°$ divided by a whole number, or the images overlap. So the angles are $\frac{180°}p$, $\frac{180°}q$, $\frac{180°}r$, with the sum $180°$. So $\frac1p + \frac1q + \frac1r = 1$ for the third time. The triangles have the angles $60°, 60°, 60°$, or $90°, 45°, 45°$, or $90°, 60°, 30°$.

The folded paper is the triangle itself: one border and three corners. The bill is $1 + \frac12\left(3 - \frac1p - \frac1q - \frac1r\right) = 1 + \frac12 \cdot 2 = 2$. There is one more bill with a border and nothing but corners. It has four corners of order $2$, and it needs four mirrors, in a rectangle.
:::

Did the mirrors bring new turns? No. The motions that do not turn the paper over form a tidy group of their own. If there is a motion $g$ that turns it over, then every other such motion is one that does not, followed by $g$. *So mirrors and glides at most double a group of turns and shifts*, and all orders are among $2, 3, 4, 6$ as before.

# Overdrawn
@ What can the price not see?

The bill has to be $2$ on paper and less on a ball. What about somebody who spends more?

Take the orders $2, 3, 7$. The prices are $\frac12 + \frac23 + \frac67 = 2 + \frac1{42}$. That is a tiny bit too much. No tidy group on paper pays that. Suppose that the orders belong to a triangle of mirrors, as with the kaleidoscope. Then its angles are $90°$, $60°$ and $25.7\dots°$, and their sum is $175.7\dots°$. On paper a triangle has $180°$. On a ball it has more. Here it should have less.

:::piece worlds
:::

*Choose three numbers.* If $\frac1p + \frac1q + \frac1r$ is more than $1$, the triangles close to a ball. If it is $1$, they fill the plane. If it is less, there is too much room around each corner for a plane. *On trust:* there is a third world, the *hyperbolic plane*, in which the angles of a triangle add up to less than $180°$, and more is missing the larger it is. In it there is such a triangle for all $p$, $q$, $r$ with $\frac1p + \frac1q + \frac1r < 1$, and the images in its mirrors fit together. The picture has to show it in a disc, and so it draws the triangles smaller and smaller towards the rim. In their own world they are all of the same size.

The question “which turns can live together?” has changed its meaning under our hands. *Three orders can always live together. The price decides in which world.* A sum below $2$ asks for a ball, the sum $2$ asks for paper, and above $2$ there are infinitely many possibilities, and room for all of them.

:::try cheapest
Among all triples with a price above $2$, which is the cheapest?
+++ A hint
You want $1 - \frac1p - \frac1q - \frac1r$ to be positive and as small as possible. Let $p \le q \le r$, and go through $p = 2$, $q = 3$ first.
+++ Ours
For $2, 3, r$ it is $\frac16 - \frac1r$, which is positive from $r = 7$ on, and then it is $\frac1{42}$. For $2, 4, r$ it is $\frac14 - \frac1r$, positive from $r = 5$ on, and at least $\frac1{20}$. For $p = 2$ and $q \ge 5$ it is at least $\frac12 - \frac25 = \frac1{10}$. For $p = 3$ it is smallest for $3, 3, 4$, where it is $\frac1{12}$, and for $p \ge 4$ it is at least $\frac14$. So $2, 3, 7$ is the cheapest. No triple costs more than $2$ and less than $2 + \frac1{42}$.
:::

## A fifth after all

On paper a centre of order $5$ is lonely. No tidy group has another centre beside it. But may it live *alone*, in a pattern that covers the whole plane and is in some way as orderly as a wallpaper?

Take the ten arrows of length $1$ that point from $0$ to the corners of a regular ten-sided polygon, and walk: any number of steps, each along one of the ten arrows. The places that one can reach are dust. We have to sieve them. Every such walk has a *twin*. Number the arrows from $0$ to $9$, and let the twin take the arrow with the number $3k$, less a multiple of $10$, whenever the walk takes the arrow $k$. Let us keep a place $z$ if its twin $z'$ has not gone farther than $2$ from the start.

:::piece tenth
:::

:::try twin
Why is there no dust any more? Let $z$ be any place other than $0$ that one can reach. Show that $|z|^2 \cdot |z'|^2$ is a whole number and not $0$. Conclude that two places that are kept are at least $\frac14$ apart.
+++ A hint
Multiply out $|z|^2$ as the inner product of a sum of arrows with itself. Which numbers can occur? Write $a = 2\cos 72°$ and $b = 2\cos 144°$. Show that $a + b = -1$ and $ab = -1$.
+++ Another hint
Show that $|z|^2 = r + sa$ with whole numbers $r$ and $s$. What is then $|z'|^2$?
+++ Ours
In $|z|^2$ each step has the inner product $1$ with itself, and each pair of steps occurs twice, so it gives twice the cosine of a multiple of $36°$. These numbers are $\pm a$, $\pm b$ and $\pm2$. From the pentagon we know $1 + a + b = 0$. So $|z|^2 = r + sa$ with whole numbers $r$ and $s$. For the twin each angle is multiplied by $3$. This exchanges $a$ and $b$: $3 \cdot 72° = 216°$ has the same cosine as $144°$, and $3 \cdot 144° = 432°$ the same as $72°$. So $|z'|^2 = r + sb$.

The product is $r^2 + rs(a + b) + s^2ab$. We have $ab = 4\cos 72°\cos 144° = 2\cos 216° + 2\cos 72° = b + a = -1$. So it is $r^2 - rs - s^2$, a whole number. It could be $0$ only if $\frac rs$ were a zero of $t^2 - t - 1$, and those are irrational, or if $r = s = 0$. But $|z|^2 = r + sa$ is not $0$. (This also shows that $z = 0$ exactly if $z' = 0$. So the twin of a place does not depend on the walk that leads there.)

Now let $y$ and $z$ be two places that are kept. Their difference is a place that one can reach, with the twin $y' - z'$, whose length is at most $4$. So $|y - z| \ge \frac1{|y' - z'|} \ge \frac14$.
:::

If one turns the picture by a tenth, each walk becomes another walk, and its twin is turned by three tenths, so it stays within the distance $2$. *So the pattern has a centre of order $10$.* The motions that carry it to itself are a tidy group, for each of them is known from where it sends three of the places that do not lie in a line. By the law of the four orders there is no other centre. There is no shift either. A shift by $s$ would send $0$ to $s, 2s, 3s, \dots$, and the twins $s', 2s', 3s', \dots$ would have to stay within the distance $2$.

But press “Shift”, and see how nearly it fits. If $s'$ is short, then most of the places have a place at the other end of the arrow $s$, and only those whose twins are near the rim lose their partner. One can find shifts that fit as well as one likes, but none that fits.

In 1982 Dan Shechtman saw in his microscope that a piece of metal, aluminium with manganese, scattered electrons into a pattern with a tenfold centre. Crystals were understood as atoms that repeat in three directions, and such a crystal cannot do this, for the reason that you know. The report appeared in 1984, and in 2011 Shechtman received the Nobel Prize in Chemistry. The law about the four orders was not wrong. It speaks of patterns that repeat, and a solid can be orderly without repeating.

:::try four
A walk is given by whole numbers. With $w$ for the turn by a fifth, each place is $n_0 + n_1w + n_2w^2 + n_3w^3$, because $1 + w + w^2 + w^3 + w^4 = 0$ and the opposite arrows are only the negatives. What does the turn by a fifth do to the four numbers? In a space with four dimensions, is there a lattice that has a symmetry of order $5$? Which step in our proof with the shortest arrow would go wrong there?
+++ Ours
Multiply by $w$, and replace $w^4$ by $-1 - w - w^2 - w^3$. So $(n_0, n_1, n_2, n_3)$ goes to $(-n_3,\ n_0 - n_3,\ n_1 - n_3,\ n_2 - n_3)$. This carries whole numbers to whole numbers, and after five times one is back.

To make distances fit, let the four numbers stand for the pair $(z, z')$, two points in two planes, so a point in four dimensions. The pairs form a lattice, and $(z, z') \mapsto (wz, w^3z')$ is a symmetry of order $5$ that keeps all distances. (The twin of the arrow number $2$ has the number $6$, so $w' = w^3$.) It turns two planes at once, by different angles.

In the proof we added two of five arrows, since in a plane two of them are nearly opposite. The five arrows here do not lie in one plane. For $z = 1$ and $z' = 1$ the length is $\sqrt2$. The sum of the first and the third has the length $\sqrt{0.38\dots + 2.61\dots} = \sqrt3$, which is longer and not shorter.
:::

The pattern with the lonely centre is the shadow of a part of a lattice in four dimensions, and that lattice repeats.

## What else it does not see

**It does not see the group behind the number of motions.** Three groups of turns of a ball have $24$ motions: those of a pyramid over a polygon with $24$ sides, of a prism over one with $12$ sides, and of the cube. The prices tell them apart, but $N$ alone does not.

**It needs a pattern that closes up.** Take a screw that never ends, and let it advance by $1$ while it turns by an angle that is no fraction of a full turn. Its motions are tidy, since in space one can go away upwards. And yet no motion of it, other than nothing, is a shift. If one asks for shifts in as many directions as there are dimensions, order returns. *On trust:* then there are only finitely many kinds in each dimension. If mirror images count as one, there are $17$ in the plane, $219$ in space, and $4783$ in four dimensions.

**It gives numbers, and somebody has to build.** On the ball the solution $2, 3, 5$ needed the twelve points. On paper the seventeen bills needed seventeen patterns. The price says what is possible. That it is there is another matter.

# Your turn
@ What does it cost?

In each of these problems one has to find what is counted, and what it costs. Open the hints late.

## Four problems

:::try fourteen
**Fourteen poles.** A tidy group of turns of a ball has exactly $14$ poles. Which group can it be? How can one tell which one it is by looking at the poles?
+++ A hint
How many poles are there for two kinds, and for three?
+++ Ours
With two kinds there are $2$ poles. So there are three kinds, and the number of poles is $N + 2$. So $N = 12$. The table has two lines with three kinds and twelve motions: $2, 2, n$ with $n = 6$, and $2, 3, 3$. The first is a prism over a hexagon. Its poles are $6 + 6 + 2$, and twelve of them lie on one great circle. The second is the tetrahedron, with $6 + 4 + 4$. There no great circle holds more than six of the poles.
:::

:::try ribbon
**A ribbon.** A pattern on an endless ribbon has shifts in one direction only, and no mirrors and glides. Let its group be tidy, made of turns and shifts of the plane. Which centres can it have, and how many kinds? What do the prices add up to? Find a price for the *open end* of a ribbon so that the bill is $2$ again.
+++ A hint
A centre whose order is not $2$ would give a second direction. For the kinds use the half turns about $c + \frac12s$.
+++ Another hint
Roll up the ribbon by its shifts, and it becomes a tube. What does a half turn do to the tube? Compare with a prism over a polygon with very many sides.
+++ Ours
If $v$ is a shift and $g$ a turn that is not a half turn, then $gv$ points in another direction. So all centres have the order $2$. If $c$ is one, the others are $c + \frac12s$, and two of them are of one kind if the shifts differ by twice a shift. All shifts are multiples of a shortest one, so there are two kinds. So there are either no centres, or two kinds with the prices $\frac12 + \frac12 = 1$.

Rolled up, the ribbon is a tube with two open ends. Give each end the price $1$. Then the shifts alone cost $1 + 1 = 2$. A half turn exchanges the two ends, so the folded tube is a bag with two corners below and *one* open end: $\frac12 + \frac12 + 1 = 2$.

The price $1$ is what $1 - \frac1m$ becomes when $m$ grows without end. An open end is a centre of order infinity, infinitely far away. In this way the two bills of the ribbon are the limits of $n, n$ and of $2, 2, n$ on the ball. If one takes more and more sides, makes the ball larger to match, and stays near its equator, the pyramid and the prism turn into ribbons.
:::

:::try eightyfour
**The most motions.** Take a closed surface with an inside and an outside and with $g \ge 2$ holes, such as a pretzel. For it $V - E + F = 2 - 2g$. Let a finite group of $N$ motions act on it, none of which turns the surface over. Each of them, except nothing, leaves only finitely many points alone, and near such a point it acts like a turn. Show that $N \le 84\,(g - 1)$.
+++ A hint
Fold the surface up by the group. Draw a net on the folded surface that has all kinds of centres among its corners, and lift it back to the surface. How many corners, edges and faces has the lifted net?
+++ Another hint
Over a corner of order $m$ there are $\frac Nm$ corners, over each edge and each face there are $N$. The folded surface is closed too, and it has an inside, so its number is $2 - 2h$ with some $h \ge 0$. Then use the cheapest price above $2$.
+++ Ours
Let the net on the folded surface have $V_0$, $E_0$ and $F_0$, with $V_0 - E_0 + F_0 = 2 - 2h$. Lifted, it has $NE_0$ edges, $NF_0$ faces and $\sum\frac Nm$ corners. So
$$2 - 2g = N\left(\sum\frac1m - E_0 + F_0\right) = N\left(2 - 2h - \sum\left(1 - \frac1m\right)\right) .$$
For a ball in place of the pretzel the left side is $2$, and this is our old equation, proved for the third time.

Here the left side is negative. So $X = \sum\left(1 - \frac1m\right) + 2h - 2$ is positive, and $N = \frac{2(g-1)}X$. How small can $X$ be? For $h \ge 2$ it is at least $2$. For $h = 1$ there must be a centre, and $X \ge \frac12$. For $h = 0$ and five kinds or more it is at least $\frac12$. With four kinds, not all of order $2$, it is at least $\frac32 + \frac23 - 2 = \frac16$. With three kinds the smallest is $\frac1{42}$, for $2, 3, 7$. Fewer kinds are too cheap. So $X \ge \frac1{42}$ and $N \le 84\,(g - 1)$.

Adolf Hurwitz proved this in 1893. For $g = 3$ there is a surface with exactly $168$ motions.
:::

:::try wild
**Two turns that obey nothing.** Take two axes at a right angle, and a turn about each by the angle whose cosine is $-\frac35$. Show that a chain of these turns and their opposites is never “nothing”, unless somewhere a turn is followed at once by its own opposite.
+++ A hint
Look at the names. With $i = (0, e_1)$ and $j = (0, e_2)$ the names are $\frac1{\sqrt5}(1 \pm 2i)$ and $\frac1{\sqrt5}(1 \pm 2j)$. Leave the roots away, and calculate with whole numbers.
+++ Another hint
If a chain of $L$ turns were nothing, then the product of $L$ factors $1 \pm 2i$, $1 \pm 2j$ would be $\pm\sqrt5^{\,L}$. So calculate modulo $5$. There one may replace $i$ and $j$ by the tables
$$i = \begin{pmatrix} 2 & 0\\ 0 & -2 \end{pmatrix}, \qquad j = \begin{pmatrix} 0 & 1\\ -1 & 0 \end{pmatrix},$$
because they obey the same rules: $i^2 = j^2 = -1$ and $ij = -ji$. What is special about the tables of the four factors?
+++ Ours
If $\cos 2\alpha = -\frac35$, then $\cos^2\alpha = \frac15$, so the names are as in the hint. Suppose that a chain of $L \ge 1$ turns is nothing. Then the product of the $L$ factors is $\pm\sqrt5^{\,L}$. Its parts are whole numbers, so $L$ is even, and the product is divisible by $5$. So with the tables modulo $5$ it is zero. But modulo $5$ each of the four factors is a column times a row:
$$\begin{aligned}
1 + 2i &= \begin{pmatrix} 0\\ 1 \end{pmatrix}\begin{pmatrix} 0 & 2 \end{pmatrix},\\
1 - 2i &= \begin{pmatrix} 1\\ 0 \end{pmatrix}\begin{pmatrix} 2 & 0 \end{pmatrix},\\
1 + 2j &= \begin{pmatrix} 1\\ -2 \end{pmatrix}\begin{pmatrix} 1 & 2 \end{pmatrix},\\
1 - 2j &= \begin{pmatrix} 1\\ 2 \end{pmatrix}\begin{pmatrix} 1 & -2 \end{pmatrix} .
\end{aligned}$$
In a product of such factors, each row meets the next column and gives a number. So the product is the first column times the last row, multiplied by these numbers. Go through the sixteen cases: a row times a column is $0$ modulo $5$ only for $1 + 2i$ next to $1 - 2i$, and for $1 + 2j$ next to $1 - 2j$. These are the opposites, and they do not stand side by side. So the product is not zero modulo $5$. This is a contradiction.

So all chains are different motions, and there are infinitely many. It is dust, and as free as can be: no rule whatever connects the two turns.
:::

## Still open

You have seen two turns of a ball that make dust. *How evenly does the dust fall?* Take two turns at random, and all chains of length $L$. As $L$ grows, their dots fill the ball evenly. It is believed that nearly always they do so as fast as one could wish, with an error that shrinks by a fixed factor with each step. *On trust:* Jean Bourgain and Alex Gamburd proved in 2007 that this is so if the numbers in the turns are algebraic, that is, zeros of polynomials with whole coefficients, and if the turns make dust as free as in the last problem. The two turns of that problem are of this kind. For turns taken at random it is not known.

The seventeen has its open side too. *On trust:* the kinds of patterns have been counted in up to six dimensions, where there are more than twenty-eight million. Is there a way to read their number from a price, as in the plane?

:::answer 3
**Which turns can live together?** Answer for the last time. Say what is counted, what it has to add up to, and why.
:::

:::ours
**Our answer.** Two turns about different centres are never alone. On paper they bring a shift with them, and the shift is carried round by the turns. If the group is tidy, there is a shortest shift, and so only halves, thirds, quarters and sixths can live beside another centre. On a ball there is no room for a shift. There two turns bring other turns, and only very few distances between the axes let them close up.

Behind both stands one count. A centre of order $m$ costs $1 - \frac1m$. Fold up the world until each place occurs only once. At a centre of order $m$ this part of a full turn is missing, and to close up, two full turns have to be missing in all. Paper is flat, so its centres pay exactly $2$. This leaves four lists, and seventeen with mirrors. A ball is round already, and with $N$ motions its centres pay $2 - \frac2N$. This leaves the pyramids, the prisms and three single groups. Whoever pays more than $2$ gets a world with more room.

The price says what may exist. That it does exist one must show by building it, and then the numbers sometimes leave no choice where to put the points. The price is silent about patterns that never close up. There a centre of order $10$ can live in the middle of a pattern that is orderly everywhere and repeats nowhere, as long as it lives alone.
:::

:::found
- Two mirrors make a turn, and two turns make a third at the corner of a triangle
- Which two pins leave a sheet of paper tidy, with a proof
- Only the orders $2$, $3$, $4$ and $6$ on paper, proved twice
- The price $1 - \frac1m$, and the sum $2 - \frac2N$ on a ball
- All finite groups of turns of a ball, and the icosahedron from $5h^2 = 1$
- What two turns of a ball make, and why every turn has two names
- The bag: why the budget is $2$
- Seventeen patterns as seventeen ways to spend $2$
- The hyperbolic plane, for those who spend more
- A pattern with a centre of order $10$ that never repeats
- At most $84\,(g - 1)$ motions on a surface with $g$ holes
:::
