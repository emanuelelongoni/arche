---
id: dev.grp.crystal.seventeen.footprints
title: How many patterns can fill the plane?
status: draft
commission: the reading "how-many-patterns-fill-plane" of the inquiry "rotations" in docs/proposals/levels, written for brief 12 of docs/commissions/trust-2026-12
checks: dev.grp.crystal.seventeen.footprints/checks/
mathematics: dev.grp.crystal.seventeen.footprints/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Somebody has walked across fresh snow, left foot, right foot, left foot, right foot. Imagine that the trail has no beginning and no end, and that beside it lie [many others][^snow], each a copy of the first, pushed straight sideways and always by the same distance.

[^snow]: ![snow]
  Feet of the lighter colour are turned over. Each row goes to itself if it is reflected in its dashed line and then pushed along the line by one step.

One step carries the left foot to the right one. A right foot is a left foot turned over, so this step has a reflection in it. And still there is no line in which the snow is its own mirror image. A pattern can use a reflection and have no mirror.

What else can a pattern do? It can have shifts, turns, mirrors, and steps like this one, in every mixture. One would expect a long list, or one without end.

:::write guess line
How many kinds of patterns can fill the plane? Write down a number, and in a few words what you count as one kind.
:::

## What counts as one kind

A *motion* is a map of the plane that keeps all distances. It has the form $\gamma(x) = Ax + b$, and its *part* $A$ is a turn about $0$ or [a reflection in a line through $0$](/read/dev.geo.motions.isometry.seven-trees). If $A$ is a reflection, the motion turns the plane over. It is then a reflection in some line, or a [*glide*](/read/dev.geo.motions.centre.impossible-brooch): a reflection in a line, followed by a shift along this line that is not $0$. The step in the snow is a glide.

The motions that carry a pattern to itself form its group $\Gamma$. We study patterns that repeat in two directions: among the shifts in $\Gamma$ there are two that are not parallel, and the shifts other than $0$ do not get arbitrarily short. Then the shifts in $\Gamma$ form a [*net*][^net] $L$. It consists of the vectors $k\,p + l\,q$ with whole numbers $k$ and $l$, for two shifts $p$ and $q$ that are not parallel.

[^net]: Take a shortest shift $p \ne 0$, and among the shifts not parallel to $p$ a shortest one, $q$. If a shift were not of the form $k\,p + l\,q$, one could subtract such a vector and be left with $xp + yq \ne 0$, where $|x|, |y| \le \frac12$. This is shorter than $q$, and shorter than $p$ if $y = 0$.

The parts say a lot about the net. If $\gamma \in \Gamma$ has the part $A$ and $v$ is in $L$, then the motion $\gamma$ after the shift by $v$ after $\gamma^{-1}$ is the shift by $Av$. So *every part carries the net to itself*. It sends $p$ and $q$ to shifts of the same lengths, and only finitely many shifts have these lengths. So there are only finitely many parts. The turns among them are the multiples of $\frac{360°}m$ for one number $m$, and [a net allows only](/read/dev.geo.motions.right-angle.squared-paper) $m = 1, 2, 3, 4, 6$.

When are two patterns of one kind? They may show feet or flowers, they may be large or small, and that should not matter. What matters is how the motions work together. So we call two patterns *of one kind* if their groups are isomorphic. This sounds generous, for an isomorphism knows nothing of lengths and lines. But it can always be seen in the plane.

:::atom grp.crystal.affine | An isomorphism is a change of coordinates
Let $\varphi$ be an isomorphism between the groups of two patterns that repeat in two directions. Then there is a map $\alpha(x) = Fx + c$, with a linear map $F$ that can be undone, such that $\varphi(\gamma) = \alpha \circ \gamma \circ \alpha^{-1}$ for all $\gamma$.
:::

So one may stretch and slant a pattern, as long as it stays a pattern of the same motions, and nothing else is allowed. Shifts go to shifts, turns to turns by the same angle or the opposite one, mirrors to mirrors, glides to glides.

:::pause yes
Bricks lie in straight rows and columns, each four times as long as it is high, and only shifts count. Is this pattern of one kind with the squares of a page of squared paper, if there, too, only shifts count?
+++
Yes. The first net has the shifts $(4k, l)$, the second the shifts $(k, l)$. The change of coordinates $(x, y) \mapsto (\frac x4, y)$ carries the first net to the second. No motion does this, not even together with a change of scale, because in the squared paper two shortest shifts are at a right angle, and in the bricks all shortest shifts are parallel.
:::

::drills kinds

## Without turning over

Begin with patterns in which nothing is turned over. The turns among the parts are the multiples of $\frac{360°}m$. Let $\rho$ be the turn by $\frac{360°}m$ about $0$.

For $m = 1$ there are only shifts. A change of coordinates carries $p$ and $q$ to $(1, 0)$ and $(0, 1)$, so all these patterns are of one kind.

Let $m \ge 2$. Some motion in $\Gamma$ has the part $\rho$. It is a turn about some point, a *centre*. *Put the origin there.* This one choice does nearly all the work. Now $\rho$ itself is in $\Gamma$, and every motion in $\Gamma$ is one of its powers followed by a shift from $L$. So the net and the number $m$ tell us the whole group. What can the net be?

:::write basis proof | A net that can be turned
Let $m$ be $3$, $4$ or $6$, and let $v \ne 0$ be a shortest shift in $L$. Show that $v$ and $\rho v$ generate the net. Why does it follow that for each of these $m$ all patterns with turns and shifts only are of one kind?
+++ hint
If a shift is not of the form $kv + l\rho v$, subtract such a vector until the rest is as small as possible. How long is it?
+++
The vectors $v$ and $\rho v$ are not parallel, so each shift is $xv + y\rho v$ with real numbers $x$ and $y$. Subtract $kv + l\rho v$, where $k$ and $l$ are the whole numbers nearest to $x$ and $y$. The rest $w$ is a shift, too, and $w = x'v + y'\rho v$ with $|x'|, |y'| \le \frac12$. If both are not $0$, then $|w| < |x'||v| + |y'||\rho v| \le |v|$, since $v$ and $\rho v$ are not parallel. If exactly one is not $0$, then $|w| \le \frac12|v|$. As $v$ is a shortest shift, both cases are impossible. So $w = 0$.

For two such patterns with the same $m$, turn the second and change its scale until the shortest shifts $v$ agree. Then the nets agree, and so do the groups.
:::

For $m = 2$ the part $\rho$ is $x \mapsto -x$. It carries every net to itself, and it commutes with every linear map. So again a change of coordinates carries $p$ and $q$ to $(1, 0)$ and $(0, 1)$, and there is one kind. Since a change of coordinates keeps the number of parts, different $m$ give different kinds. *Without turning over there are five kinds, one for each of $m = 1, 2, 3, 4, 6$.* They are called p1, p2, p3, p4 and p6.

::drills turns

## One line and no turn

Now let some motion turn the plane over. Suppose first that there are no turns. Then there are just two parts, the part that does nothing and one reflection $\sigma$: two different reflections, one after the other, would make a turn. Let the line of $\sigma$ be horizontal.

Take a shift $v$ in $L$. Then $v + \sigma v$ is a shift along the line, and $v - \sigma v$ is a shift at a right angle to it. Let $a$ be a shortest shift along the line and $b$ a shortest one across. We get $2v = ka + lb$ with whole numbers $k$ and $l$. If only one of them were odd, then $\frac12a$ or $\frac12b$ would be a shift, and these are too short. So either $k$ and $l$ are even for every shift $v$, and [the net is made of rectangles][^nets] with the sides $a$ and $b$. Or $c = \frac12(a + b)$ and $d = \frac12(a - b)$ are shifts, too. Then they generate the net, it is made of rhombuses, and $\sigma$ exchanges $c$ and $d$.

[^nets]: ![nets]
  The two ways in which a reflection can carry a net to itself. In the first it keeps $a$ and turns $b$ round. In the second it exchanges $c$ and $d$.

Let $\gamma$ be a motion in $\Gamma$ with the part $\sigma$. It is a reflection in some horizontal line, followed by a shift along it by some $u$, and done twice it is the shift by $e = 2u$. This $e$ is in $L$, and it lies along the line, so it is a multiple of $a$.

:::write one-line proof | Three kinds
You may replace $\gamma$ by the motion $\gamma'$ that does $\gamma$ and then a shift $v$ from $L$. How does $e$ change? Conclude that for the net of rectangles there are at most two kinds of patterns, and for the net of rhombuses at most one.
+++ hint
Write $\gamma(x) = \sigma x + y$. What is $\gamma(\gamma(x))$?
+++ hint
What values does $v + \sigma v$ take if $v$ runs through a net of rectangles? And if $v = c$?
+++
From $\gamma(x) = \sigma x + y$ we get $\gamma(\gamma(x)) = x + \sigma y + y$, so $e = y + \sigma y$. For $\gamma'$ we have $y + v$ in place of $y$, so $e$ becomes $e + v + \sigma v$.

In a net of rectangles take $v = ka + lb$. Then $v + \sigma v = 2ka$. So we can change $e$ by all even multiples of $a$, and reach $e = 0$ or $e = a$. In a net of rhombuses $c + \sigma c = c + d = a$. So we can reach $e = 0$.

Put the origin on the line of $\gamma$. Then $\gamma(x) = \sigma x + \frac12e$, and every motion in $\Gamma$ is a shift from $L$, or $\gamma$ followed by such a shift. So $L$, $\sigma$ and $e$ tell us the whole group. Two nets of rectangles are carried to each other by stretching along the line and across it, and so are two nets of rhombuses. This commutes with $\sigma$. So there are at most $2 + 1$ kinds.
:::

[All three exist][^three]. The net of rectangles with $e = 0$ gives pm, with mirrors. The net of rectangles with $e = a$ gives pg, and this is the snow. Its motions that turn over have the squares $a + 2ka$, all odd multiples of $a$. None of them is $0$, so none of these motions is a reflection. That is why the snow has no mirror. The net of rhombuses gives cm.

[^three]: ![three]
  The mirrors are drawn. In pm the feet stand opposite each other everywhere. In cm there are mirrors as well, but the feet are moved by half a step from one strip between two mirrors to the next.

They are three different kinds. A change of coordinates carries mirrors to mirrors, so pg is neither of the others. It carries shifts to shifts, too. In pm every shift is one along the mirrors plus one across them, and both belong to the net. In cm the shift $c$ is not such a sum.

:::pause no
In a pattern with a quarter turn among its parts there is a point about which the whole pattern can be turned by $90°$. Suppose now that a reflection is among the parts. Is there a line in which the whole pattern can be reflected?
+++
No, not always, and the snow shows it. A motion whose part is a turn, not by a whole number of full turns, leaves a point alone. A motion whose part is a reflection may leave no point alone.
:::

::drills line

## A pin through a centre

There remain the patterns with turns and with something that turns the plane over. Let the turns among the parts be the multiples of $\frac{360°}m$, so now $m$ is $2$, $3$, $4$ or $6$. There seem to be endless possibilities: the line of a reflection or a glide could lie anywhere between the centres.

Push a pin through a centre for the turn $\rho$ by $\frac{360°}m$, and put the origin there. We call a centre for this turn a *full* centre. Take a motion $\gamma$ in $\Gamma$ that turns the plane over, and look only at where it sends the pin. Let $x = \gamma(0)$, so that $\gamma(z) = \sigma z + x$ with a reflection $\sigma$. We know two things about $x$.

1. *The point $x$ is a full centre.* Undo $\gamma$, turn about the pin, and do $\gamma$ again. This is a turn about $x$ by $\frac{360°}m$ in the other direction, and it is in $\Gamma$.
2. *The vector $x + \sigma x$ is a shift in $L$*, because $\gamma$ done twice is the shift by this vector.

Every motion in $\Gamma$ is a power of $\rho$, or $\gamma$ after such a power, followed by a shift from $L$. So $m$, $L$, $\sigma$ and $x$ tell us the whole group. Conversely, if $\rho$ and $\sigma$ carry a net $L$ to itself and $x$ satisfies both conditions, then these motions form a group with the net $L$. And only the place of $x$ up to shifts matters, since $\gamma$ may be followed by a shift.

But up to shifts there are very few full centres. The turn by $\frac{360°}m$ about $x$ sends $z$ to $\rho z + (x - \rho x)$. So $x$ is a full centre exactly if $x - \rho x$ is in $L$. For $m = 2$ this says $2x \in L$, and [up to shifts][^centres] there are four such points. For $m = 3$ there are three, for $m = 4$ two, and for $m = 6$ only the pin itself.

[^centres]: For $m = 6$ the vector $x - \rho x$ is $x$ turned by $-60°$, so it is in $L$ exactly if $x$ is. For $m = 4$ and $m = 3$ let $v$ be a shortest shift and use the net generated by $v$ and $\rho v$. It has three such points for $m = 3$ and two for $m = 4$, up to shifts. The other centres can be [counted, too](/atom/grp.centres.count).

So we have at most four cases for each net and each $\sigma$. And one more thing helps: the pin was put into any full centre. We may move it to another one, $s$. Seen from there, $\gamma$ sends the pin to $\gamma(s) - s$, so
$$x \quad\text{becomes}\quad x + \sigma s - s .$$

**Sixths of a turn.** Up to shifts there is only one full centre, so we may take $x = 0$. The six shortest shifts point to the corners of a regular hexagon, and $\sigma$ carries this hexagon to itself. So its line goes through two corners or through the middles of two sides. As $\sigma\rho$ has a line of the other sort, we may choose the first. So there is one kind, p6m.

**Quarters of a turn.** The net is squared paper, and as before we may choose $\sigma$ with its line along a shortest shift. Up to shifts there are [two full centres][^paper], the corner $0$ of a square and its middle $h$. So $x = 0$ or $x = h$. Both are possible, for $h + \sigma h$ is a shift. This gives two kinds, p4m and p4g.

[^paper]: ![paper]
  The full centres of a pattern with quarter turns. No shift carries a dark one to a hollow one. In p4m each motion of the pattern keeps the two sorts apart. In p4g the motions that turn over exchange them.

:::pause
Why are p4m and p4g really different? Ask whether a mirror can go through a full centre.
+++
In p4m the motion $\sigma$ is a reflection in a line through the pin. In p4g look at the two sorts of full centres, those that shifts carry to $0$ and those that shifts carry to $h$. Shifts keep the sorts, and so does the turn $\rho$, since $\rho h - h$ is a shift. But $\gamma$ exchanges them: it sends $0$ to $h$, and $h$ to $\sigma h + h$, which is a shift. So every motion in p4g that turns over exchanges the sorts, and none leaves a full centre alone. *In p4g no mirror goes through a centre for quarter turns.* A change of coordinates carries such centres to such centres and mirrors to mirrors.
:::

**Thirds of a turn.** Now it is your turn. The net consists of [triangles][^triangles] with equal sides, and up to shifts the full centres are $0$, $h$ and $-h$. This time the two sorts of lines are two cases, for $\sigma$, $\sigma\rho$ and $\sigma\rho^2$ all have lines of the same sort.

[^triangles]: ![triangles]
  The corners of the net, the middle $h$ of a triangle that points up, and the middle of one that points down, which shifts carry to $-h$. The vectors $2h$ and $-h$ differ by the shift $3h$.

:::write thirds proof | Two kinds with thirds
Let the lower side of the triangle with the corner $0$ and the middle $h$ be horizontal.

1. Let the line of $\sigma$ be horizontal. Where does $\sigma$ send $h$, up to shifts? Show that one can always reach $x = 0$ by moving the pin.
2. Let the line of $\sigma$ be vertical. Show that moving the pin changes nothing, but that $x$ must be a shift anyway.
3. In which of the two patterns do mirrors go through all full centres?
+++ hint
In the first case what is $\sigma s - s$ for $s = h$, up to shifts? Use that $3h$ is a shift.
+++ hint
In the second case use that $x + \sigma x$ is a shift.
+++
We write $\equiv$ for "up to shifts from $L$". So $3h \equiv 0$.

1. The horizontal reflection sends the triangle that points up to one that points down, and it leaves the corner $0$ alone. So $\sigma h \equiv -h$. For a full centre $s$ we get $\sigma s - s \equiv -2s \equiv s$. So moving the pin to $s$ changes $x$ into $x + s$, and with $s = -x$ we reach $0$. This is p31m.
2. The vertical reflection sends each triangle that points up to one that points up. So $\sigma h \equiv h$, and $\sigma s - s \equiv 0$ for all full centres $s$. But $x + \sigma x \equiv 2x$ must be a shift, and $3x$ is one. So $x = 3x - 2x$ is a shift, and we may take $x = 0$. This is p3m1.
3. In p3m1 the motion $\sigma$ sends each full centre $s$ to $s$ up to a shift. So $\sigma$ followed by this shift leaves $s$ alone. It turns the plane over, and so it is a reflection in a line through $s$. In p31m the turn $\rho$ and the shifts keep the three sorts of full centres, and $\sigma$ exchanges the sorts of $h$ and $-h$. So every motion that turns over exchanges them, and no mirror goes through $h$. The two kinds are different.
:::

**Halves of a turn.** Here the net can be of the two sorts that we know from the patterns with one line, and up to shifts the full centres are the halves of shifts. If the net is made of rectangles, $x$ can be $0$, $\frac12a$, $\frac12b$ or $\frac12(a + b)$. If it is made of rhombuses, $x$ can be $0$, $\frac12c$, $\frac12d$ or $\frac12(c + d)$.

| net | $x$ | what comes out | kind |
|---|---|---|---|
| rectangles | $0$ | mirrors in two directions | pmm |
| rectangles | $\frac12a$ | mirrors across, only glides along | pmg |
| rectangles | $\frac12b$ | mirrors along, only glides across | pmg, seen from the side |
| rectangles | $\frac12(a + b)$ | glides in both directions, no mirror | pgg |
| rhombuses | $0$ | mirrors in two directions | cmm |
| rhombuses | $\frac12c$ or $\frac12d$ | no pattern with this net | |
| rhombuses | $\frac12(c + d)$ | mirrors in two directions | cmm, with the pin in another centre |

:::pause
Check the last two lines of the table.
+++
The reflection $\sigma$ exchanges $c$ and $d$. For $x = \frac12c$ and for $x = \frac12d$ we get $x + \sigma x = \frac12(c + d)$, and this is not in the net. But done twice, $\gamma$ must be a shift of the pattern.

For $x = \frac12(c + d)$ move the pin to $s = \frac12c$. Then $\sigma s - s = \frac12(d - c)$, and $x$ becomes $\frac12(c + d) + \frac12(d - c) = d$. This is a shift, so we may take $x = 0$.
:::

So with halves there are four kinds. The mirrors tell pmm, pmg and pgg apart. In cmm there are mirrors in two directions as in pmm, but its net is not made of rectangles.

::drills pin

## Seventeen

Without turning over there were $5$ kinds, with one line and no turn $3$, and with turns and lines $4 + 2 + 2 + 1 = 9$.

:::atom grp.crystal.seventeen | The seventeen kinds
Up to isomorphism there are exactly $17$ groups of patterns that repeat in two directions: p1, p2, p3, p4, p6, pm, pg, cm, pmm, pmg, pgg, cmm, p3m1, p31m, p4m, p4g and p6m.
:::

Each of these groups has a pattern. Take one foot, so small and so far from the centres and mirrors that it touches none of its images, and draw all of them. A motion that carries this pattern to itself carries the foot to one of its images, just as some motion in the group does. A foot has no symmetry of its own, so the two motions are the same.

:::figure seventeen
One pattern of each kind, all made from the same foot. The lines are the mirrors.
:::

Evgraf Fedorov found this list in 1891, and George Pólya found it again in 1924. Three questions were enough: which nets are possible, which turns, and where does one point go?

::live grp-crystal/own-pattern

## Which kind is it?

Here is a wallpaper. Must one now look for its net, for a pin and for $x$? There is a quicker way: count three things.

1. For each centre on no mirror write down its *order*, the largest $n$ such that the turn by $\frac{360°}n$ about it is in the group. Centres that a motion of the pattern carries to each other are counted once.
2. Do the same for the centres that lie on mirrors.
3. Put two mirrors into one *border* if they cross, or if a motion of the pattern carries one to the other, or if one gets from one to the other in several such steps. Count the borders.

All this can be seen with paper. Roll and fold the pattern until all points that belong together lie on each other. The mirrors become the edge of the folded paper, and the borders are the pieces of this edge. The centres on mirrors become its corners, and the other centres become tips inside.

:::atom grp.crystal.folding | Three counts are nearly enough
Isomorphic groups have the same three counts. If two groups of patterns have the same three counts, then they are isomorphic, or one of them is p1 and the other pg.
:::

In p1 and in pg there is neither a centre nor a mirror, so all counts are empty. But the folded papers differ. That of p1 is a torus, the surface of a ring. The snow folds up to a Klein bottle, on which a left foot that walks on far enough comes back as a right foot.

:::pause
A wallpaper has mirrors, and all its mirrors form one border. There is one centre of order $4$ on no mirror, and one of order $2$ on mirrors, each up to motions of the pattern. Which kind is it?
+++
It is p4g. The turns are quarters, so only p4, p4m and p4g are possible. The first has no mirrors. In p4m a mirror goes through every centre for quarter turns, for $\sigma$ sends $h$ to itself up to a shift. And the counts of p4g are these.
:::

::drills names

And in space? The same questions can be asked there: shifts in three directions, turns about axes, mirrors, screws. A crystal is such a pattern. The number of kinds is again finite, and this holds in each dimension.

:::atom grp.crystal.finitely-many | Finitely many in each dimension
For each $n \ge 1$ there are, up to isomorphism, only finitely many groups of patterns that repeat in $n$ independent directions of $\mathbb R^n$.
:::

How many there are, one has to count. The lists that others have made have $219$ kinds in dimension $3$ and $4783$ in dimension $4$, [the second one made with a computer][^count].

[^count]: H. Brown, R. Bülow, J. Neubüser, H. Wondratschek and H. Zassenhaus, *Crystallographic Groups of Four-Dimensional Space*, 1978. There are [numbers for the dimensions 5 and 6](/atom/grp.crystal.finitely-many), too. If a pattern and its mirror image count as two whenever no motion that keeps right hands right carries one to the other, the number for space is $230$.

:::recall guess
This was your guess. Did you count in the same way?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two patterns are of one kind if their groups are isomorphic, and then a change of coordinates carries one group to the other.
- The parts of the motions carry the net of the shifts to itself. This leaves very few turns and very few nets.
- A motion is known if one knows its part and where it sends one point. With the pin in a full centre there are at most four places for this point, up to shifts.
- A reflection among the parts need not give a mirror. The square of the motion decides.
- To name a pattern, count the centres off the mirrors, the centres on them, and the borders.
:::

## Problems

:::write no-mirror-glides proof | A glide between the mirrors
In pm and in cm take a horizontal mirror. Show that in cm there is a glide along a line that is no mirror, and that in pm there is none.
+++ hint
Every motion that turns over is the reflection $\sigma$ in the given mirror, followed by a shift $v$ from the net. Split $v$ into a vector along the mirror and one across.
+++
Put the origin on the mirror. Write $v = u + n$ with $u$ along the mirror and $n$ across it. The motion $z \mapsto \sigma z + v$ is the reflection in the horizontal line through $\frac12n$, followed by the shift by $u$. This line is a mirror exactly if the reflection in it, $z \mapsto \sigma z + n$, is in the group, that is, if $n$ is in the net.

In cm take $v = c = \frac12a + \frac12b$. Then $u = \frac12a \ne 0$, and $n = \frac12b$ is not in the net. So this is a glide along a line that is no mirror.

In pm we have $v = ka + lb$, so $n = lb$ is always in the net. The line of each motion that turns over is a mirror.
:::

:::write thirteen proof | Thirteen
Look at the finite groups of matrices with whole numbers as entries, with two rows and two columns, whose inverses have whole numbers as entries, too. Two such groups $G$ and $H$ count as one if $H = UGU^{-1}$ for a matrix $U$ of the same sort. Use the seventeen kinds to show that there are exactly $13$ of them.
+++ hint
For a group $G$ take all maps $z \mapsto gz + v$ with $g \in G$ and a vector $v$ with whole coordinates. After a change of coordinates this is the group of a pattern. Which property tells that a pattern comes from such a $G$?
+++ hint
In which kinds is there a point such that every part occurs as the part of a motion that leaves this point alone?
+++
Let $G$ be such a group and $\Gamma_G$ the group of the maps $z \mapsto gz + v$. For vectors $u, w$ let $B(u, w)$ be the sum of the numbers $gu \cdot gw$ over all $g \in G$. This is a scalar product that all $g$ keep. In coordinates for which it is the usual one, $\Gamma_G$ consists of motions and is the group of a pattern, with the vectors with whole coordinates as its net.

*Conjugate groups and isomorphic patterns.* If $H = UGU^{-1}$, then $z \mapsto Uz$ carries $\Gamma_G$ to $\Gamma_H$. Conversely let $\Gamma_G$ and $\Gamma_H$ be isomorphic. Then a map $\alpha(z) = Fz + c$ carries the first to the second. It carries the net to the net, so $F$ and $F^{-1}$ have whole entries, and it carries the parts to the parts, so $H = FGF^{-1}$.

*Which kinds occur.* In $\Gamma_G$ every part occurs in a motion that leaves $0$ alone. Conversely suppose that a pattern has a point such that every part belongs to a motion that leaves this point alone. Put the origin there and write everything in a basis of the net. Then the parts are matrices $G$ with whole entries, and the group is $\Gamma_G$. So we must count the kinds with such a point.

Without turning over, the pin is such a point, or any point for $m = 1$: $5$ kinds. With one line and no turn it exists if there is a mirror: pm and cm, but not pg. With turns and lines such a point must be a full centre, and in it one may put the pin. Then a motion that turns over leaves the pin alone, so $x = 0$ is possible. This gives pmm, cmm, p3m1, p31m, p4m and p6m. In pmg and pgg it is impossible: with $x = 0$ the kind is pmm or cmm. In p4g it is impossible, because no mirror goes through a full centre. Together there are $5 + 2 + 6 = 13$.
:::
