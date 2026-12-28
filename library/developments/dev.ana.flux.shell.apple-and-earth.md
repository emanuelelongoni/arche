---
id: dev.ana.flux.shell.apple-and-earth
title: Why does the Earth pull as if it were a point?
status: draft
commission: the reading "what-closed-surface-counts" of the inquiry "flux" in docs/proposals/levels, written on issue 1636
mathematics: dev.ana.flux.shell.apple-and-earth/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

An apple comes loose high up in a tall tree. In the first second it falls about $4.9$ metres, if the air hardly matters. Every stone of the Earth pulls at it. The nearest one is some ten metres away, the farthest nearly thirteen thousand kilometres.

Newton did not add up all these stones. He calculated with one distance only, the one to the centre, about $6371$ kilometres, as if everything were heaped up there. But nothing is heaped up there. By what right?

:::write guess line
Suppose that the Earth were hollow, an empty ball with a thick even crust, and that you floated inside, not far from the wall. In which direction would you be pulled?
:::

## One stone

Two stones pull at each other, and the pull falls with the square of the distance. At the distance $r$ from a stone of the mass $m$ everything is accelerated towards it by

$$\frac{G\,m}{r^2} .$$

Why the square? This has been measured, and it is assumed here. But the square has a meaning that one can see. Think of [a sphere round the stone][^stone], with the radius $r$. It has the area $4\pi r^2$. Multiply the pull by this area:

$$\frac{G\,m}{r^2}\cdot4\pi r^2 = 4\pi G\,m .$$

The radius has gone. On a larger sphere the pull is weaker, and there is more room, in exactly the same ratio.

[^stone]: ![stone]
  Two spheres round one stone. The arrows on the outer one are shorter, and in all just as much goes in.

For any field of arrows one can count in this way what passes through a surface. On each small piece take the part of the arrow that is perpendicular to it, times the area of the piece, and add up. This is the *flux* through the surface. What runs along the surface does not pass through it and does not count. Here we count what goes in as positive.

:::pause
What if the stone is not in the middle of the sphere? And if it lies outside?
+++
One can calculate that the arrows $\frac x{|x|^3}$ have the divergence $\frac3{|x|^3} - \frac{3\,|x|^2}{|x|^5} = 0$ at every place but the stone. So nothing begins or ends on the way. Neighbours cancel in space [just as round loops in the plane](/read/dev.ana.flux.green.the-wheel-knows), and what is left is the border.

If the stone lies outside, as much goes out as comes in, and the flux is $0$. If it lies inside, cut out a small ball round it. Between the small sphere and the large one nothing begins, so both have the same flux, $4\pi G\,m$.
:::

So a closed sphere does not notice where in its inside the stone lies, and it does not notice the stones outside at all. For many stones the arrows add up, and so do the fluxes. Taken for a whole body whose mass is spread out, this is the law with which we count:

$$\text{flux into a sphere} = 4\pi G\cdot\text{mass inside} .$$

## Count, and look from all sides

The law tells only a sum over the whole sphere. How the pull is spread over it remains open. [It might be strong on one side and weak on the other.][^constant]

[^constant]: Add the same arrow everywhere, as if a constant wind were blowing. What comes in on the one side goes out on the other, and every sphere counts the same as before. So the counting alone never determines the field.

Here the shape of the Earth helps. Suppose that it is made of even shells round one centre: the density depends only on the depth. Then it looks the same from all sides. Turn it about the axis through the centre and the apple. Nothing has changed, so the pull on the apple has not changed either. But an arrow that is not changed by such a turn lies on the axis. So the pull is directed along the line to the centre, and at the same distance from the centre it is equally strong everywhere.

Now the sum is easy. On the sphere with the radius $r$ about the centre the pull has the same size $g(r)$ everywhere, and it is perpendicular to the sphere. So

$$4\pi r^2\,g(r) = 4\pi G\,M(r) , \qquad g(r) = \frac{G\,M(r)}{r^2} ,$$

where $M(r)$ is the mass that is nearer to the centre than $r$. This is the pull of a point at the centre with the mass $M(r)$.

:::atom ana.flux.shell | Only what lies below pulls
Let the density $\varrho(r)$ be a continuous function of the distance from the centre. There is exactly one field with continuous first derivatives that has the sources $4\pi\varrho$ and points along the line through the centre, equally strongly in all directions. At the distance $r > 0$ it is $\frac{M(r)}{r^2}$, where $M(r)$ is the mass inside. With the factor $G$ and directed inwards this is the pull.
:::

Where the density jumps, as at the surface or at the wall of a hollow, the calculation above still gives the pull, from the counting and the symmetry. Only the slope of the pull jumps there.

Outside $M(r)$ is the whole mass. This is Newton's right. It rests on two things: on the square, and on the even shells.

:::pause
The Moon is about $60.3$ times as far from the centre of the Earth as the apple. How strongly does the Earth pull there? Compare this with the Moon's way: a circle of $384\,400$ kilometres radius in $27.32$ days.
+++
$\frac{9.82}{60.3^2} \approx 0.00270$ metres per second in each second. On a circle the acceleration is $\left(\frac{2\pi}T\right)^2r$, and with $T = 27.32$ days this is about $0.00272$. The two agree within about one percent. [A little must be missing][^moon], since the Moon pulls at the Earth as well.
:::

[^moon]: The two go [round their common centre](/read/dev.phys.force.two-bodies.throw-the-road-away), and the distance between them shrinks and grows as if the Earth had the mass of both. The Moon has about $\frac1{81}$ of the Earth's mass.

::drills count

## In the hollow

Now to the empty ball. Float anywhere inside. A sphere about the centre through your place has no mass inside, so $g = 0$. There is no pull, in any direction, whether you are at the centre or close to the wall.

This is hard to believe. Is the wall not much nearer on one side? Newton had [another proof][^newton], and it looks at exactly this doubt. From your place draw a [narrow double cone][^cones], to the wall in front of you and to the wall behind. In front it cuts out a small piece at the distance $r_1$, behind a larger one at the distance $r_2$. The line meets the sphere at the same angle at both ends. So the areas are in the ratio $r_1^2 : r_2^2$. The pulls of equal areas are in the ratio $\frac1{r_1^2} : \frac1{r_2^2}$. The larger piece is farther away, and both pull equally. Such cones fill all directions, and everything cancels in pairs.

[^newton]: *Principia*, book I, proposition 70. Proposition 71 treats a place outside of the shell.

[^cones]: ![cones]
  A thin shell, and a double cone through a place inside. The far piece is larger, in the ratio of the squares of the distances. A thick crust consists of many thin shells.

::proofs hollow

:::pause
Imagine that the pull fell with the distance itself, and not with its square. Would the hollow still be free of pull?
+++
No. In front there is an area in proportion to $r_1^2$, and it pulls with $\frac1{r_1}$ for each unit of area, together in proportion to $r_1$. Behind it is $r_2$. So on every line that is cut unequally the farther piece would win. Away from the centre you would be pulled towards the centre, and only at the centre itself there would be no pull. For the square the two agree at every place.
:::

:::recall guess
This was your guess about the hollow Earth.
:::

## Down a mine

Climb down into a mine. The crust above you no longer pulls, for you are in its hollow. Only the ball below you counts. It has less mass than the whole Earth, but you are nearer to its centre. Which of the two wins?

If the density were the same everywhere, the mass below would be in proportion to $r^3$, and $g(r)$ in proportion to $\frac{r^3}{r^2} = r$. The pull would become weaker from the first step on. For the real Earth it is different.

::live ana-flux/own-earth

:::pause
When does the pull grow on the way down? Compare the density $\varrho(r)$ at your place with the mean density $\bar\varrho(r)$ of the ball below you.
+++
$M'(r) = 4\pi r^2\varrho(r)$, so
$$g'(r) = 4\pi G\,\varrho(r) - \frac{2\,G\,M(r)}{r^3} = 4\pi G\left(\varrho(r) - \tfrac23\,\bar\varrho(r)\right) ,$$
since $M(r) = \frac{4\pi}3r^3\bar\varrho(r)$. Going down, the pull grows where $g'(r) < 0$, that is, where the density is less than two thirds of the mean density of all that lies deeper. It gets weaker where the density is more than that.
:::

The mean density of the Earth is about $5.51$ grams in a cubic centimetre, and two thirds of it are $3.67$. The rocks of the crust have between $2.6$ and $2.9$. So in a mine through such rock the pull [grows with the depth][^depth]. It is not enough that the Earth is denser inside than outside. It must be so by enough.

[^depth]: ![depth]
  The pull in a model of the Earth (red), calculated from densities that were found with the waves of earthquakes, and in an even ball (line). In the model it is $9.82$ at the surface and $10.69$ at the edge of the core, $2891$ kilometres down. After that it falls to $0$. The densities are those of the Preliminary Reference Earth Model by Dziewonski and Anderson, 1981. The Earth is not exactly made of even shells. It turns, and it is slightly flattened.

:::note
*Try it on paper.* Take a globe with a radius of ten centimetres. Down to where would the deepest mine reach, about four kilometres? $\frac4{6371}$ of ten centimetres is $0.06$ millimetres, perhaps the thickness of the paper on it. Everything that is known about the density further down was calculated from outside: from the pull, from the turning of the Earth, and from earthquakes.
:::

::drills mine

:::write whole-proof proof | The pull of even shells, with nothing in front of you
Assume that the flux into each sphere is $4\pi G$ times the mass inside, and that the density depends only on the distance from the centre. Derive the pull at the distance $r > 0$. Say where each of the two assumptions is used, and what follows outside, and in an empty hollow about the centre.
+++ hint
First the direction, then the size.
+++
*Direction.* A turn about the axis through the centre and the place $x$ changes neither the body nor $x$, so it does not change the pull at $x$. An arrow that all these turns leave as it is lies on the axis. *The same size.* A turn about the centre that takes $x$ to another place $y$ at the same distance takes the pull at $x$ to the pull at $y$. So the part directed to the centre is the same number $g(r)$ on the whole sphere. For this the even shells were needed.

*Size.* The pull is perpendicular to the sphere, so the flux inwards is $4\pi r^2g(r)$. By the law of counting it is $4\pi G\,M(r)$. So $g(r) = \frac{G\,M(r)}{r^2}$.

Outside of the body $M(r)$ is the whole mass, and the pull is that of a point. In an empty hollow about the centre $M(r) = 0$, so $g(r) = 0$. At the centre itself every turn leaves the arrow as it is, so it is $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The pull falls with the square, and spheres grow with the square. So a closed sphere counts the mass inside, wherever it lies.
- Counting gives one sum. Only the symmetry tells how it is spread.
- A body of even shells pulls everything outside as if its mass were at the centre.
- In an even hollow ball there is no pull anywhere, neither at the centre nor beside the wall.
- On the way down the pull grows where the rock is lighter than two thirds of the mean density below, and gets weaker where it is heavier.
:::

## Problems

:::write thread short | A long thread
A straight, very long, even thread has the mass $\lambda$ on each metre. Take it as infinitely long. How strongly does it pull at the distance $r$?
+++ hint
Which surface looks to the thread as a sphere looks to a point?
+++
A cylinder about the thread, with the radius $r$ and the length $L$. The thread looks the same when it is shifted, turned, or reflected, so the pull is directed straight to it and depends only on $r$. Through the two lids nothing passes. So $2\pi rL\,g = 4\pi G\,\lambda L$, and $g = \frac{2G\lambda}r$. This pull falls with the distance and not with its square.
:::

:::write cavity proof | A hollow in the wrong place
In a ball of the same density $\varrho$ everywhere there is an empty hollow in the shape of a ball. Its centre is at the point $c$, measured from the centre of the large ball. Show that the pull in the hollow has the same size and the same direction everywhere. When is it $0$?
+++ hint
A hollow is a ball taken away.
+++
In a full even ball the pull at the place $x$ inside, measured from its centre, is $-\frac{4\pi}3G\varrho\,x$, since the mass below is $\frac{4\pi}3|x|^3\varrho$. Put the missing ball back, and take its pull away again. At a place $x$ in the hollow this gives
$$-\tfrac{4\pi}3G\varrho\,x + \tfrac{4\pi}3G\varrho\,(x - c) = -\tfrac{4\pi}3G\varrho\,c .$$
$x$ has gone. The pull points from the centre of the hollow to the centre of the large ball. It is $0$ exactly if the two centres are the same.
:::

::problem x.ana.forms.point-charge
