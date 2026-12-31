---
id: dev.grp.centres.two-centres.paper-on-the-table
title: Must a pattern with two centres repeat?
status: draft
commission: the reading "must-pattern-repeat" of the inquiry "rotations" in docs/proposals/levels
mathematics: dev.grp.centres.two-centres.paper-on-the-table/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Mark two points $p$ and $q$ on a table. Lay a sheet of paper over them, and make four moves:

1. turn the sheet backwards by a third of a full turn about the mark $q$,
2. backwards by a third about the mark $p$,
3. forwards by a third about $q$,
4. forwards by a third about $p$.

The marks stay where they are on the table. Only the sheet moves. The four angles add up to zero, so the sheet is straight again.

:::write guess line
Is it back in its place? If not, how far away is it?
:::

## The turning cancels

Let $g$ be the turn about $p$ and $h$ the turn about $q$, both forwards. The motion on the right is done first. So the four moves together are $ghg^{-1}h^{-1}$. For any angles write
$$g(x) = A(x - p) + p, \qquad h(x) = B(x - q) + q .$$
Here $A$ and $B$ are turns about the point $0$, [the *linear parts*](/read/dev.geo.motions.centre.impossible-brooch) of $g$ and $h$. They say what happens to arrows. In a product the linear parts are multiplied, and turns about $0$ commute. So the linear part of $ghg^{-1}h^{-1}$ is $ABA^{-1}B^{-1} = 1$. The whole is a shift.

:::write shift proof | How far?
Find the vector $v$ of the shift $ghg^{-1}h^{-1}$.
+++ hint
$ghg^{-1}h^{-1}$ is the shift by $v$ exactly if $gh(x) = hg(x) + v$ for all $x$.
+++ hint
Calculate $gh(x) - hg(x)$. The part with $x$ must disappear.
+++
We have
$$\begin{aligned} gh(x) &= AB(x - q) + A(q - p) + p, \\ hg(x) &= BA(x - p) + B(p - q) + q . \end{aligned}$$
Since $AB = BA$, the difference is
$$\begin{aligned} v &= AB(p - q) - A(p - q) - B(p - q) + (p - q) \\ &= (1 - A)(1 - B)(p - q) . \end{aligned}$$
:::

$v = (1 - A)(1 - B)(p - q)$. What does this say? If $A$ is a turn by $\alpha$, the map $1 - A$ carries an arrow to the difference of the arrow and the turned arrow. So it multiplies all lengths by $2\,\bigl|\sin\frac\alpha2\bigr|$, and only $0$ goes to $0$, if $\alpha$ is not a whole number of full turns.

:::pause
How far has the sheet moved in our case, with thirds of a turn?
+++
$2\sin 60° = \sqrt3$. So the factor is $\sqrt3 \cdot \sqrt3 = 3$. [The sheet has moved][^flags] by exactly three times the distance of the two marks.
:::

[^flags]: ![flags]
  A flag on the sheet before the first move and after each of the four. At last it is upright again, three times as far away as the marks are from each other.

*The turning cancels and the moving does not.* The shift is $0$ exactly if the centres are the same point or one of the two turns is the identity. From now on the centres are different, and neither turn is the identity.

::live grp-centres/four-moves

::drills shift

## A second direction

Now let the sheet carry a pattern that goes on without end, and suppose that $g$ and $h$ carry the pattern to itself. Then the shift by $v$ does it, too, and so do the shifts by $2v$, $3v$, $-v$ and so on. The pattern repeats in one direction, like a border.

Can one get a second direction from this?

:::pause
Let $\tau_v$ be the shift by $v$. Which motion is $g\tau_vg^{-1}$?
+++
It carries $g(x)$ to $g(x + v) = g(x) + Av$. So it is the shift by $Av$. [A motion turns the shifts](/read/dev.geo.motions.centre.impossible-brooch) along with everything else.
:::

$v$ and $Av$ are equally long. They lie on one line only if $Av = v$ or $Av = -v$. The first is impossible, since $g$ is not the identity. The second means that $g$ is a half turn. In every other case there are shifts in two directions.

:::atom grp.centres.two-centres | Two turns about different centres
Let a group $\Gamma$ of motions of the plane contain a rotation $g \ne 1$ about $p$ and a rotation $h \ne 1$ about another point $q$.

(a) Then $ghg^{-1}h^{-1}$ is a shift by a vector other than $0$.

(b) If $g$ is not a half turn, $\Gamma$ contains shifts by two linearly independent vectors.

(c) If $g$ is not a half turn and $\Gamma$ is discrete, then $\Gamma$ is a crystallographic group, and each rotation in $\Gamma$ has the order $1$, $2$, $3$, $4$ or $6$.
:::

The two new words come at once. First the exception.

:::pause
What do two *half* turns about $p$ and $q$ produce? Which shifts do you find in the group that they generate?
+++
$gh$ is already a shift, because two half turns make a full one. $gh(x) = 2p - (2q - x) = x + 2(p - q)$. Write $t = gh$. Then $h = gt$, since $g^2 = 1$, and $gtg = hg = t^{-1}$. So every product of $g$ and $h$ can be brought into the form $t^n$ or $t^ng$ with a whole number $n$, and all these occur. $t^n$ is the shift by $2n(p - q)$, and $t^ng$ is the half turn about the point $p + n(p - q)$. So all shifts go in the same direction. The pattern may be a ribbon, such as $\ldots$ S S S S S $\ldots$
:::

::drills second

## Few motions near each point

What does (c) mean? Choose for $g$ a third of a turn and for $h$ a turn by $1°$. The group contains shifts in two directions, but there are so many that they carry each point arbitrarily close to every other. For let $B$ be the linear part of $h$. Take a shift by a vector $u \ne 0$, for example the one from (a). With it the group contains the shift by $Bu$, and so also the one by $Bu - u$. This vector is shorter than $u$ by the factor $2\sin 0.5° \approx 0.017$, and it is not $0$. Go on in this way until you have a vector $w$ as short as you like. Now $w$ and $Aw$ are independent. Any arrow is $sw + tAw$ with real $s$ and $t$. If one rounds $s$ and $t$ to whole numbers, one gets the vector of a shift in the group that differs from the arrow by at most $|w|$.

If the colours of a picture with this symmetry change only gradually from place to place, the whole picture has one colour. One excludes such groups by a condition.

:::atom grp.crystal.group | Discrete, crystallographic
A group $\Gamma$ of motions is *discrete* if for each distance $r$ only finitely many of its motions carry the point $0$ to a point at a distance of at most $r$.

It is a *crystallographic group* if it is discrete and if there is a number $R$ such that every point of the plane has at most the distance $R$ from some image of $0$.
:::

So the first condition says "not too many motions", the second "not too few". The group of the ribbon satisfies the first and not the second.

Now a hope that sounds plausible.

:::pause no
"A discrete group with infinitely many elements must contain a shift by a vector other than $0$. For there are only few motions near each point, so sooner or later the motions must repeat." Is this right in the plane? In space?
+++
In the plane the conclusion is right, but not the reason. The motions need not repeat: the shifts by $(n, 0)$ with whole $n$ are all different, and they form a discrete group. Here is a proof. If some element turns the plane over, multiplication by it pairs the elements that do so with those that do not. If none does, there is nothing to pair. In both cases infinitely many elements do not turn the plane over. Suppose that none of them is a shift, except the identity. Then all others are turns, and two different centres would give a shift. So all are turns about one point $c$. But these move $0$ by at most $2|c|$, and there are only finitely many such elements. This is a contradiction.

In space it is not right. Take a *screw*: turn about an axis by $1$ radian and move along the axis by $1$ at the same time. Let $0$ lie on the axis. The $n$-th power moves $0$ by $n$ along the axis, so only finitely many powers move $0$ by at most $r$. So the group is discrete. But the $n$-th power turns by $n$ radians. For $n \ne 0$ this is never a whole number of full turns, because $\pi$ is no fraction. So the group contains no shift except the identity.
:::

The screw does not satisfy the second condition. All images of $0$ lie on the axis, and there are points as far from it as you like. With both conditions the hope is true, in every dimension.

:::atom grp.crystal.bieberbach | Bieberbach's theorem
In a crystallographic group of dimension $n$ the vectors of the shifts form a lattice with a basis of $n$ vectors, and the linear parts of all elements form a finite group.
:::

We quote this theorem for all dimensions. In the plane, *with two centres, one of them not only for half turns*, one can see it directly. We have two independent shifts already, by $v$ and by $Av$, where $A$ is the linear part of the turn that is no half turn. So the group satisfies the second condition: write a point as $sv + tAv$ and round $s$ and $t$. This gives an image of $0$ at a distance of at most $|v|$, so $R = |v|$ will do for *all* points. Now to the lattice. First we show that few shifts suffice to make all of them.

:::write basis proof | A shortest shift and a next one
Let $L$ be the set of all vectors of shifts in a discrete group of motions of the plane, and let $L$ contain two linearly independent vectors. Choose $a$ in $L$ as short as possible, but not $0$. Then choose $b$ in $L$ as short as possible, but not on the line of $a$. Show that $L$ consists of all $ma + nb$ with whole numbers $m$ and $n$.
+++ hint
Every vector $w$ of $L$ is $xa + yb$ with real numbers. Subtract whole numbers, until $|x| \le \frac12$ and $|y| \le \frac12$.
+++ hint
How long is the remainder at most? Treat $y \ne 0$ and $y = 0$ separately.
+++
Such $a$ and $b$ exist, because only finitely many vectors of $L$ are shorter than a given one. With two vectors $L$ contains their sum and their difference. So all $ma + nb$ lie in $L$.

Now let $w$ be in $L$. Write $w = xa + yb$ and subtract whole multiples of $a$ and $b$. The remainder $w' = x'a + y'b$ with $|x'|, |y'| \le \frac12$ lies in $L$.

If $y' \ne 0$, then $w'$ is not on the line of $a$. If $x' = 0$, its length is at most $\frac12|b|$. If $x' \ne 0$, then $x'a$ and $y'b$ are not parallel, so $|w'| < \frac12|a| + \frac12|b| \le |b|$. In both cases $w'$ is shorter than $b$, against the choice of $b$.

So $y' = 0$, and $|w'| \le \frac12|a|$. By the choice of $a$ this means $w' = 0$. So $w$ is a whole combination of $a$ and $b$.
:::

If $\Gamma$ contains a motion with the linear part $A$, then $A$ carries $L$ to itself, because $g\tau_vg^{-1} = \tau_{Av}$. So $A$ carries $a$ and $b$ to vectors of $L$ of the same lengths. There are only finitely many of these, and $A$ is known from the images of $a$ and $b$. So there are only finitely many linear parts. And [the rotations of a lattice](/read/dev.grp.reflections.crystal.five-arrows) come in. Only the orders $1, 2, 3, 4, 6$ remain.

Let us go back to the question. *Two centres, one of them not only for half turns, and few motions near each point: then the pattern repeats in two directions, and every turn other than the identity has one of the four orders $2$, $3$, $4$ and $6$.* Nobody has asked for the repetition. It comes by itself.

::drills discrete

:::recall guess
It is straight, but not in its place. It has moved by three times the distance of the marks.
:::

## What to take with you

- $ghg^{-1}h^{-1}$ measures how much two motions fail to commute. For two turns about different centres it is a shift, by $(1 - A)(1 - B)(p - q)$.
- $g\tau_vg^{-1} = \tau_{Av}$. If $v \ne 0$ and $g$ is a turn, but neither the identity nor a half turn, then $v$ and $Av$ are two independent directions.
- Discrete means: not too many motions near a point. Crystallographic means in addition: not too few.
- In space there are infinite discrete groups in which only the identity is a shift. The powers of a screw can form one.

## Problems

:::write parking proof | Sideways into the gap
A car stands at the edge of the street and looks in the direction of the $x$-axis. With the wheel turned fully to the left it drives on a circle about a point $l$, at the distance $R$ to its left. With the wheel turned fully to the right it drives about a point $r$, at the distance $R$ to its right. These two points move with the car.

The driver makes four moves. Each turns the car by the angle $\alpha$, in one direction or the other: forwards with the wheel to the left, forwards with the wheel to the right, backwards with the wheel to the left, backwards with the wheel to the right.

(a) Let $g$ be the turn by $\alpha$ against the clock about the place of $l$ at the beginning, and let $h$ be the turn by $\alpha$ with the clock about the place of $r$ at the beginning. Let the motion $m$ carry the car from the beginning to where it stands now. Show that $m$ becomes $mg$ after one more move of the first kind. What happens with the other three moves?

(b) Where does the car stand at the end? Show that it has moved exactly sideways, by $4R(1 - \cos\alpha)$ to the left.

(c) How far is this for $R = 5$ metres and $\alpha = 20°$?
+++ hint
For (a): where is the left centre when the car stands at $m$? How does one write a turn about $m(l)$ with the help of $g$ and $m$?
+++ hint
For (b): $1 - B$ with $B = A^{-1}$. Multiply out $(1 - A)(1 - A^{-1})$.
+++
(a) Now the left centre is at $m(l)$. The turn about this point by $\alpha$ is $mgm^{-1}$. After the move the car stands at $mgm^{-1}m = mg$. In the same way the other moves make $mh$, $mg^{-1}$ and $mh^{-1}$ out of $m$. For driving backwards with the wheel to the left turns about the left centre with the clock, so by $g^{-1}$, and so on.

(b) At the beginning $m = 1$. After the four moves the car stands at $ghg^{-1}h^{-1}$. Later moves stand further to the right here, because the centres move with the car. By the theorem this is the shift by $(1 - A)(1 - A^{-1})(l - r)$, since the linear part of $h$ is $A^{-1}$. Now
$$(1 - A)(1 - A^{-1}) = 2 - A - A^{-1} = 2 - 2\cos\alpha .$$
This multiplies every arrow by the number $2 - 2\cos\alpha$. And $l - r$ is the arrow of length $2R$ to the left. So the car has moved to the left by $(2 - 2\cos\alpha) \cdot 2R = 4R(1 - \cos\alpha)$, and it looks in the old direction.

(c) $\cos 20° \approx 0.940$. So it is about $20 \cdot 0.060 = 1.2$ metres.
:::

::problem x.grp.centres.two-quarters
