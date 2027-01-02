---
id: dev.top.connected.components.people-who-never-meet
title: Is a space nothing but its pieces side by side?
status: draft
commission: the reading "what-pieces-space" of the inquiry "connected" in docs/proposals/levels
mathematics: dev.top.connected.components.people-who-never-meet/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Three people stand at three different places. They may move, but no two of them may ever be at the same place. We call two arrangements *of the same kind* if one can be changed into the other. How many kinds are there?

On a line there are six, one for each order, for nobody can overtake. On a circular track there are two: going round once from Anna, against the clock, one meets either Ben and then Clara, or Clara and then Ben. In a field there is only one kind. If two people want to change places, they walk around each other.

::live top-connected/three-people

An arrangement on the line is a point $(a, b, c)$ of space with [three different coordinates][^space]. A change of arrangements is a path in this space of points. So we have counted the pieces of a space.

[^space]: The arrangements on the line form the space without the three planes $a = b$, $a = c$ and $b = c$. They cut it into six wedges.

If somebody tells us all the pieces of a space, do we know the space? Is it nothing but its pieces, laid side by side?

:::write guess line | Pieces side by side
Let $f$ be a real function on a space that is constant on each piece. Must it be continuous? Guess, and give your reason in one line.
:::

## Two ways to cut a space into pieces

There are two ways to say what a piece is.

*With paths.* Two points belong together if a path leads from one to the other. One can stand still, walk back, and walk on. So every point belongs together with itself, the relation goes both ways, and [it passes from step to step][^relation]. Therefore the space is divided into classes. They are called its *path components*.

[^relation]: Such a relation is called an *equivalence relation*. It divides a set into classes that do not overlap. [What does a part inherit?](/read/dev.top.built.patching.cut-and-join)

*With colours.* Take a point $x$, and all connected parts of the space that contain $x$. The point $x$ alone is one of them, and they all contain $x$. So [their union is connected][^union]. It is the largest connected part that contains $x$. Call it $C(x)$, the *component* of $x$.

[^union]: If one takes at least one connected part, and all the parts taken have a common point, then their union is connected. And a connected part stays connected if one adds points that it touches. [Can a space be in one piece although one cannot walk across it?](/read/dev.top.connected.building.no-first-step)

Can two components overlap? If $C(x)$ and $C(y)$ share a point $z$, then $C(x)$ is a connected part that contains $z$, so it lies in $C(z)$. Then $C(z)$ is a connected part that contains $x$, so it lies in $C(x)$. Hence $C(x) = C(z)$, and in the same way $C(y) = C(z)$. So two components are equal or have no common point.

:::atom top.connected.components | The pieces of a space
Every point $x$ of a space lies in a largest connected part, its *component*. Two components are equal or disjoint, and each component is closed. The points that can be reached from $x$ by a path form its *path component*. It lies in the component of $x$.
:::

A component is closed, because one may add all the points that it touches, and it stays connected. But it is already the largest connected part. So nothing was added.

If a path leads from $x$ to $y$, then its beginning leads from $x$ to each point on the way. So the path stays inside the path component of $x$. Hence one can walk between any two points of the path component without leaving it, over $x$ if necessary. So [it is connected](/read/dev.top.connected.countable-holes.more-routes-than-holes), and it contains $x$. So it lies in $C(x)$.

:::pause
The curve $y = \sin \frac1x$ for $0 < x \le 1$ and the wall of all $(0, y)$ with $-1 \le y \le 1$ form a space. How many components has it, and how many path components?
+++
One component, for the whole is connected. Two path components, the curve and the wall, for no path leads from one to the other. So the colours see one piece where the walkers see two.
:::

::drills pieces-of

## Painting the pieces

Now to the question whether a space is its pieces side by side. What should that mean? If two spaces are laid [side by side][^sum] without any connection, one can treat each of them alone. A set is open if its part in each of them is open. A function is continuous if it is continuous on each of them. In particular each piece may be painted in a colour of its own, as one likes.

[^sum]: This is the *disjoint union*, or *sum*, of the spaces. [How are points glued?](/read/dev.top.built.quotient-map.the-superfluous-point)

:::pause no
Let $X$ consist of the numbers $0$ and $1, \frac12, \frac13, \frac14, \dots$ Between any two of them a real number is missing. So no connected part has two points, and [the pieces are the single points][^dots]. Paint $0$ red and all the others blue. Has every point a neighbourhood in its own colour?
+++
No. Every neighbourhood of $0$ contains the blue points $\frac1n$ for all large $n$. The other points are alone on some small stretch, so for them all is well.
:::

[^dots]: ![dots]
  Each number is a piece by itself. But the point $0$ does not stand alone.

:::atom top.connected.false-sum | Not true for every space
"If a function is constant on each component of a space, then it is continuous." The space of $0$ and all $\frac1n$ shows that this is false.
:::

In this space the pieces are all the same, single points. The space with the points $0, 1, 2, 3, \dots$ has pieces of the same kind, and equally many. But there every painting is allowed. So the list of the pieces does not tell us the space. What is missing is how the pieces lie to each other.

What went wrong? The piece $\lbrace 0 \rbrace$ is not *open*. Suppose that all pieces are open. Then everything is fine: around each point there is a neighbourhood that lies in its piece, and what the other pieces do does not matter. So we must ask when the pieces are open.

:::recall guess
It need not be continuous. It is, whatever its values are, if all pieces are open. Which of the two cases did you have in mind when you gave your reason?
:::

## If one can walk near every point

Suppose that every point of $X$ has a neighbourhood in which one can walk between any two points. (The way may be long and the neighbourhood large.) Fix a point $x$, and [let us call a point *good* if a path leads to it from $x$][^good].

[^good]: ![good]
  Near a good point all points are good, and near a bad one all are bad. One walks to the neighbourhood and then on inside it.

*Near a good point $y$ all points are good.* Walk from $x$ to $y$, and then on inside the neighbourhood of $y$.

*Near a bad point $y$ all points are bad.* If a point $z$ in the neighbourhood of $y$ were good, one could walk from $x$ to $z$, and on to $y$ inside the neighbourhood.

So the good points form an open set, and so do the bad ones. This has two consequences. First, every path component is open. Second, look at the component $C(x)$. It is divided into good and bad points, and this is a painting without a border. The component is connected and contains the good point $x$. So all its points are good. The two ways to cut the space give the same pieces.

:::atom top.connected.components | When the space is its pieces side by side
Suppose that every point of $X$ has a path connected neighbourhood. Then the components of $X$ are its path components, and each of them is open. A subset of $X$ is open if and only if its part in each component is open in this component.
:::

Every open set in the plane, or in $\mathbb R^n$, is of this kind. Around each of its points there is a ball that lies in it, and one can walk straight between any two points of a ball. So for open sets of $\mathbb R^n$ *connected* and *path connected* are the same, if there is a point at all.

:::pause
One of these two spaces fails to have the property, and one has it: the curve with its wall, and the curve without its wall. Where does the proof stop?
+++
A point of the wall has no path connected neighbourhood in the curve with its wall. Each of its neighbourhoods contains points of the curve, and no path leads from the wall to them. So near a bad point there may be good ones. Here the wall is a path component that is not open.
:::

This way of arguing is worth a name. *Show that a thing holds somewhere, that it spreads to near points, and that its absence spreads to near points too. In a space in one piece it then holds everywhere.*

::drills open-pieces

## The count, with proofs

Now we can prove what we said about the three people. To count the pieces of a space one needs this tool.

> Let a space be divided into some disjoint nonempty parts. If each part is open, and one can walk between any two points of the same part, then these parts are the pieces, for colours and for walkers.

For each part is connected, and a larger connected set would meet a second part. Then the first part and the rest would cut it into two open pieces.

**On the line.** For an arrangement $(a, b, c)$ look at the signs of the three differences $b - a$, $c - a$ and $c - b$. None of them is $0$, and each depends continuously on the arrangement. So the arrangements with given signs form an open set. There are $2 \cdot 2 \cdot 2 = 8$ patterns of signs. Two of them do not occur: if $b > a$ and $c > b$, then $c > a$, and in the same way with "less". The other six are the six orders. Within one order one can [walk straight][^straight] from one arrangement to another. So there are six pieces.

[^straight]: If $a < b$ and $a' < b'$, then also $(1 - t) a + t a' < (1 - t) b + t b'$ for $0 \le t \le 1$. So everybody walks straight and with constant speed to the new place, and no two ever meet.

**On the circle.** Choose [complex numbers of absolute value $1$][^circle] as places. Turn the whole circle so that Anna stands at $1$. Then Ben and Clara stand at different places of the circle without the point $1$, and this is an open interval: the angles from $0$ to $2 \pi$. So an arrangement is the same as Anna's place on the circle and two different numbers $\beta$ and $\gamma$ between $0$ and $2 \pi$. For these there are two orders, $\beta < \gamma$ and $\gamma < \beta$. Each order gives an open set, and one can walk in it: Anna moves along the circle, while $\beta$ and $\gamma$ go straight to their new values and keep their order. So there are two pieces.

[^circle]: If Anna is at $z_1$ and Ben at $z_2$, then after the turn Ben is at $z_2 / z_1$. The turn can be undone by multiplying with $z_1$. Both depend continuously on the places. The map $\varphi \mapsto \cos \varphi + i \sin \varphi$ from the interval between $0$ and $2 \pi$ to the circle without $1$ is a homeomorphism. It is continuous, and so is its inverse: the angle of $x + iy$ is $\pi - 2 \arctan \frac{y}{1 - x}$, and $1 - x$ is never $0$ there.

**In the plane.** Let two arrangements be given. Choose three new places, different from each other and from all six old ones. Let Anna walk to her new place while the others wait. The others are only two points, and [the plane without two points can be walked across][^holes]. Then Ben walks, and then Clara. In the same way one gets from the new places to the second arrangement. So there is one piece.

[^holes]: Even countably many holes do not stop a walker in the plane. [How many holes does it take to stop a walker?](/read/dev.top.connected.countable-holes.more-routes-than-holes)

:::atom top.connected.places | People who may move but never meet
Let $n \ge 1$ people stand at different places. The space of their arrangements has $n!$ components on the line, $(n - 1)!$ components on the circle, and one component in the plane.
:::

:::note
*What is left in the plane?* There is one piece, so nothing remains to be counted. But the ways are interesting. If all people walk and come back to the old places, their paths may have been braided. With two or more people [some of these braids cannot be undone](/atom/grp.braids.braid-group): one cannot change the walk little by little into standing still, if the beginning and the end are kept and nobody may meet. An example is two people who walk once around each other.
:::

::drills counting

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A space has two kinds of pieces, made with colours and made with paths. The pieces of the walkers lie inside those of the colours.
- The pieces need not be open. Only if they are is the space nothing but its pieces side by side.
- If one can walk near every point, the pieces are open, and the two kinds are the same. This holds in every open set of $\mathbb R^n$.
- To count pieces, divide the space into open parts by the signs of finitely many continuous real functions that are never $0$. Then show that one can walk between any two points of the same part.
- To prove a thing at every point of a space in one piece, show that it holds somewhere, that it spreads to near points, and that its absence spreads too.
:::

## Problems

:::write spread proof | From memory
Let $U$ be an open connected subset of the plane. Prove that any two points of $U$ are joined by a path in $U$. Then show that the path can be chosen to consist of finitely many segments that are parallel to the axes.
+++ hint
Fix a point. Call a point good if it can be reached.
+++ hint
For the second part, what do you need inside a small disc?
+++
Fix $x \in U$. Call a point of $U$ good if it can be reached from $x$ by a path in $U$ of the wanted kind. Let $y \in U$. There is a disc around $y$ that lies in $U$. From $y$ one gets to any point of the disc, and back, by one step parallel to the first axis and one parallel to the second, and one does not leave the disc: its corner point has a distance from $y$ that is not greater. So if $y$ is good, all points of the disc are good. If some point of the disc is good, then $y$ is good. Hence the good points form an open set, and so do the others. Since $U$ is connected and $x$ is good, all points are good.

For arbitrary paths the same proof works with a straight step inside the disc.
:::

:::write line proof | The open sets of the line
Show that every open subset of the line is a union of countably many disjoint open intervals, bounded or not. (It may be finitely many, or none.)
+++ hint
What are its components? How can one put the components in a list?
+++
Let $U$ be open. Its components are disjoint, and they are open, because every point of $U$ has an interval around it inside $U$. A component is a connected part of the line, so it is an interval, and since it is open, it is an open interval. Each component contains a fraction. Different components contain different fractions, because they are disjoint. The fractions are countable. So there are only countably many components.
:::

:::write cubics proof | How many kinds of cubic polynomials are there?
To the point $(a, b, c)$ of $\mathbb R^3$ belongs the polynomial $x^3 + a x^2 + b x + c$. Let $X$ consist of all points whose polynomial has three different roots in the complex numbers.

(a) Show that the polynomials in $X$ with three real roots form a path connected set, and that those with only one real root do too.

(b) For the roots $r_1, r_2, r_3$ let $\Delta = (r_1 - r_2)^2 (r_1 - r_3)^2 (r_2 - r_3)^2$. This is a polynomial in $a, b, c$, which you may use. Conclude that $X$ has exactly two components.

(c) A real cubic with three different real roots changes continuously into one with only one real root and two others that are not real. Show that on the way it has a repeated root, which may be double or triple.
+++ hint
Do not move the coefficients. Move the roots.
+++ hint
A real polynomial of degree $3$ has a real root, and if $u + iv$ is a root, so is $u - iv$. What is the sign of $\Delta$ in the two cases?
+++
(a) The coefficients are $a = -(r_1 + r_2 + r_3)$, $b = r_1 r_2 + r_1 r_3 + r_2 r_3$ and $c = - r_1 r_2 r_3$. They depend continuously on the roots. Order three real roots by size, $r_1 < r_2 < r_3$. One can walk straight from one such triple to another, and the order is kept. This gives a path between the polynomials. In the other case the roots are $r$, $u + iv$ and $u - iv$ with real $r, u$ and $v > 0$. Here too one can walk straight between two triples $(r, u, v)$, and $v$ stays positive. The coefficients are real: $-(r + 2u)$, $2ru + u^2 + v^2$ and $-r(u^2 + v^2)$.

(b) The roots are different exactly if $\Delta \ne 0$. Every polynomial in $X$ has three real roots or exactly one. If all are real, $\Delta$ is the square of a real number that is not $0$, so $\Delta > 0$. If not, number the roots so that $r_1 = r$ is real, $r_2 = u + iv$ and $r_3 = u - iv$, with $v > 0$. This does not change $\Delta$. Then $(r_2 - r_3)^2 = (2iv)^2 < 0$. And $(r_1 - r_2)(r_1 - r_3) = (r - u)^2 + v^2$ is positive, and so is its square. Hence $\Delta < 0$. So the two sets are where $\Delta > 0$ and where $\Delta < 0$. They are open, and not empty, since $x^3 - x$ and $x^3 + x$ are in them. With (a) they are the components.

(c) Along the way $\Delta$ changes continuously from a positive to a negative number. So it is $0$ at some time, and then at least two of the three roots are equal.
:::

:::write names proof | Changing the names
Let $n \ge 1$ people stand at different places on a line, and let $X$ be the space of their arrangements. A permutation of the names carries each arrangement to another one, and so it carries $X$ to itself. Show that for any two components of $X$ exactly one permutation carries the first to the second. What does this say about the number of components? What is different on the circle?
+++ hint
A component is an order. Write it as a list of names from left to right.
+++
A component consists of the arrangements in which the names, read from left to right, form a fixed list. Renaming changes the entries of the list. For two lists of the same $n$ names there is exactly one way to rename the first into the second: the first entry must become the first entry, and so on. So the components are as many as the permutations, $n!$. One says that the group of the permutations acts [simply transitively](/read/dev.grp.actions.torsor.points-without-origin) on the components.

On the circle a component is a cyclic order. Take two of them, which may be equal, and choose the new name of one person. Then the second order gives the new names of all the others. So exactly $n$ renamings carry the first component to the second, and this is only one if $n = 1$. For two equal orders they are the renamings in which everybody gets the name of the person $k$ places further on, with $k = 0, 1, \dots, n - 1$. Each of the $n!$ renamings carries the first component to one of the components, and each component is reached by $n$ of them. So there are $\frac{n!}{n} = (n - 1)!$ components.
:::
