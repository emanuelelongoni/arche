title: Between round mirrors
question: What does one see between round mirrors?
design: circles
needs: complex numbers, sequences and series, angles in a circle
colour: #46520c
form: chapters

# Two flat mirrors
@ When does it stop?

Stand two mirrors on a table, upright and touching along one edge, like an open book. Put a raisin between them. You see the raisin, you see its image in the left mirror and its image in the right one. And in the left mirror you see the right mirror, and in it another raisin.

How many are there? One can count them with real mirrors, and children do. Now bend the mirrors. Take a shiny ball, and a second one beside it. Each ball shows the other, and in the other one sees itself again, small and far inside.

:::answer 0
Two flat mirrors, two shiny balls, three of them. **What does one see between round mirrors?** How many images of one raisin are there, and where do they crowd together?
:::

Let us look from above, so that everything happens in a plane. A mirror is a line. The reflection $\sigma$ in this line sends each point to the point on the other side. A raisin at $x$ gives an image at $\sigma(x)$, and this image is reflected in the other mirror, and so on. We collect *all places that one reaches from the raisin by reflections*, in any order and as often as one likes, and call them its images. The raisin itself counts too. (With mirrors made of glass one sees only a part of them from one place, since light has to find a way to the eye. We do not ask for the way.)

The images of the mirrors are lines, too. How does one reflect in them?

:::try conjugate
Let $\sigma$ and $\tau$ be the reflections in two lines $M$ and $N$. The mirror $M$ shows an image $N' = \sigma(N)$ of the other one. Show that the reflection in $N'$ is $\sigma\tau\sigma$: first $\sigma$, then $\tau$, then $\sigma$ again.
+++ A hint
Follow a point through the three steps. $\sigma$ carries the whole scene behind the mirror and back.
+++ Ours
Let $x$ be a point and $y = \sigma(x)$. The points $y$ and $\tau(y)$ lie symmetrically to $N$. The reflection $\sigma$ keeps distances and angles, so it carries this picture to one in which $\sigma(y) = x$ and $\sigma\tau(y)$ lie symmetrically to $\sigma(N) = N'$. So the reflection of $x$ in $N'$ is $\sigma\tau\sigma(x)$.
:::

So nothing new is needed for the images of mirrors. *A mirror in a mirror is again a mirror*, and what it shows is among the images that we have collected already.

:::piece wedge
:::

Put the edge where the mirrors meet at the point $0$ and measure places by angles. One mirror has the angle $0$, the other the angle $\alpha$ with $0 < \alpha < 180^\circ$. The raisin is at the angle $\theta$ between them.

:::try angles
Which angles do the images have?
+++ A hint
The first reflection sends the angle $\theta$ to $-\theta$. What does the second one do?
+++ Another hint
What do both together do, one after the other?
+++ Ours
The reflections are $\theta \mapsto -\theta$ and $\theta \mapsto 2\alpha - \theta$. One after the other they make a turn by $2\alpha$ or by $-2\alpha$. A chain of reflections in which none is undone at once uses the two mirrors by turns. So the images have the angles $\theta + 2k\alpha$ and $-\theta + 2k\alpha$ for all whole numbers $k$, and angles count up to $360^\circ$.
:::

:::try wedges
Let $\alpha = \frac pq \cdot 180^\circ$ with a fraction in lowest terms. How many raisins are there, the first one included? How many of them stand between the two mirrors? (The raisin does not stand on a mirror or on an image of one.)
+++ A hint
The multiples of $2\alpha$, up to full turns, are the multiples of which angle?
+++ Another hint
Cut the plane into sectors of $\frac{180^\circ}q$. How many raisins has each?
+++ Ours
$2\alpha = p \cdot \frac{360^\circ}q$, and $p$ has no factor in common with $q$. So the multiples of $2\alpha$ are, up to full turns, all multiples of $\frac{360^\circ}q$. This gives $q$ places $\theta + k\frac{360^\circ}q$ and $q$ places $-\theta + k\frac{360^\circ}q$. A place of the first kind is one of the second only if $2\theta$ is a multiple of $\frac{360^\circ}q$. Then the raisin stands on a line at a multiple of $\frac{180^\circ}q$, and these lines are the mirrors and their images: the first mirror gives the lines at the even multiples of $\frac{180^\circ}q$, the second those at $p$ plus the even multiples, and lines count up to $180^\circ$. We have excluded this. So there are $2q$ raisins.

Cut the plane by these lines into $2q$ sectors. The reflections in the lines carry the set of raisins to itself, and neighbouring sectors to each other. So each sector has one raisin. The room between the mirrors consists of $p$ sectors. *So there are $p$ raisins in it.*
:::

For $p = 1$, as for $60^\circ$ or $45^\circ$, everything is in order: the room is repeated around the edge, each copy has one raisin, and no two copies overlap. For $72^\circ = \frac25 \cdot 180^\circ$ there are ten raisins, and one of them stands in the room beside the first, although nobody has put it there. Here each image of the room is there twice, with the raisin in two different places. We shall also call this *overlapping*: two images of the room overlap if they have inner points in common, unless they are the same with the raisin at the same place.

:::try dense
Now let $\frac\alpha{180^\circ}$ be irrational. Show that the images never end, and that every arc of the circle through the raisin, however short, contains some of them.
+++ A hint
If the turns by $2\alpha, 4\alpha, 6\alpha, \dots$ are all different, two of them must be close together.
+++ Ours
If two turns $2k\alpha$ and $2l\alpha$ with $k \ne l$ were equal up to full turns, $\frac\alpha{180^\circ}$ would be rational. So all places $\theta + 2k\alpha$ are different. Take an arc of the angle $\varepsilon$ and cut the circle into arcs smaller than $\varepsilon$. There are finitely many of them and infinitely many places. So two places lie in one of them, and their difference $2m\alpha$ is a turn by an angle smaller than $\varepsilon$ and not zero. Repeat this small turn: its steps cannot jump over the given arc.
:::

:::found
Two flat mirrors with an edge show finitely many raisins exactly if their angle is a rational part of $180^\circ$. The images of the room, each with its raisin, fit together without overlapping only for $180^\circ$ divided by a whole number.
:::

# Two round mirrors
@ Can it go on for ever and still come to rest?

A round mirror is a circle. The reflection in a circle with the centre $c$ and the radius $r$ sends a point $x \ne c$ to the point $x'$ on the same ray from $c$ with

$$|x - c| \cdot |x' - c| = r^2 .$$

The points of the circle stay, the outside goes in and the inside goes out. The centre goes to a point $\infty$, which we add to the plane and which lies on every line. This is not what light does on a polished ball: there a very distant thing is seen half a radius behind the surface, and not in the centre. But our rule treats lines and circles alike, as we shall now see.

:::law What a round mirror keeps
A reflection in a circle carries circles and lines to circles and lines. It keeps the size of all angles. Done twice, it moves nothing.
:::

This has [a short proof](A:geo.inversion.circles). We want one thing more. Flat mirrors have shown us that a mirror in a mirror is a mirror. Is it so for round ones?

:::try pairs
Let $C$ be a circle and $p$ a point that is neither on $C$ nor its centre, with the image $p'$. Show: a circle or a line through $p$ crosses $C$ at right angles exactly if it goes through $p'$, too.
+++ A hint
If a circle with the centre $m$ and the radius $s$ crosses $C$ at right angles, then $|m - c|^2 = r^2 + s^2$. A line through $c$ meets it in two points. What is the product of their distances from $c$?
+++ Another hint
On a line through $c$ let $f$ be the foot of the perpendicular from $m$. The two points have the distances $|cf| - h$ and $|cf| + h$ from $c$, with $h^2 = s^2 - |mf|^2$.
+++ Ours
*Circles.* Let $K$ be a circle through $p$ with the centre $m$ and the radius $s$. Let the line through $c$ and $p$ meet it in $p$ and $q$ (with $q = p$ if it only touches). With the foot $f$ of the perpendicular from $m$ and $h^2 = s^2 - |mf|^2$ the product of the distances from $c$, with a minus sign if $p$ and $q$ lie on different sides, is $|cf|^2 - h^2 = |cf|^2 + |mf|^2 - s^2 = |m - c|^2 - s^2$. The circles cross at right angles exactly if $|m - c|^2 = r^2 + s^2$, by the theorem of Pythagoras and its converse. So they do exactly if the product is $r^2$, and this means $q = p'$.

*Lines.* A line crosses $C$ at right angles exactly if it goes through $c$. The line through $c$ and $p$ contains $p'$, and no other line through $p$ does.
:::

:::try mirror_image
Let $\sigma$ be the reflection in a circle or line $M$, and $N$ another circle or line, with the reflection $\tau$. Show that $\sigma\tau\sigma$ is again the reflection in $\sigma(N)$.
+++ A hint
Two points are images of each other in $N$ if all circles and lines through both cross $N$ at right angles. What does $\sigma$ do with this sentence?
+++ Ours
Let $y$ be a point off $N$ and $\tau(y)$ its image. All circles and lines through $y$ and $\tau(y)$ cross $N$ at right angles. (For a line $N$ this is clear: a circle through $y$ and $\tau(y)$ has its centre on $N$, since $N$ is the perpendicular bisector of the two points, and a line through both is perpendicular to $N$. Conversely, a circle that crosses $N$ at right angles has its centre on $N$, and with $y$ it contains $\tau(y)$.) $\sigma$ carries circles and lines to circles and lines and keeps angles. So all circles and lines through $\sigma(y)$ and $\sigma\tau(y)$ cross $\sigma(N)$ at right angles, and these two points are images of each other in $\sigma(N)$. (Two different circles through $\sigma(y)$ that cross $\sigma(N)$ at right angles have only one more point in common, and this is the image.) With $x = \sigma(y)$ this says that the reflection of $x$ in $\sigma(N)$ is $\sigma\tau\sigma(x)$. Points of $N$ stay under $\tau$, and so points of $\sigma(N)$ stay under $\sigma\tau\sigma$.
:::

So the rule for flat mirrors still holds. It gives more than an analogy. *Reflect the whole scene, mirrors, raisin and all images, in any circle: it becomes a scene of the same kind.* The images of the new raisin between the new mirrors are the old images, moved. So one may look for the circle that makes two round mirrors easy.

:::try three_fates
Two round mirrors can cross in two points, touch in one, or have no point in common. Into which simple pair can one change them in the first two cases?
+++ A hint
A circle becomes a line exactly if it goes through the centre of the reflection.
+++ Ours
If they cross in two points, reflect in a circle around one of them. Both become lines, and these cross in the image of the other point, at the same angle. If they touch, reflect in a circle around the point of contact. Both become lines that do not meet, so parallel ones.
:::

In the third case, too, there is a simple pair: [two circles without a common point](A:geo.inversion.coaxal) can be changed into two circles with the same centre. So there are three fates.

:::law Three fates
Let $x$ be a raisin that lies on neither of two round mirrors.

*Crossing.* If the mirrors cross at an angle $\alpha$, it has finitely many images exactly if $\frac\alpha{180^\circ}$ is rational.

*Touching.* If they touch, it has infinitely many images, and these crowd only at the point of contact.

*Apart.* If they have no common point, there are two points that are images of each other in both mirrors. If the raisin is not one of them, it has infinitely many images, and these crowd at exactly these two points.
:::

:::try fates_proof
Prove the second and the third part with the simple pairs.
+++ A hint
What are two reflections in parallel lines, one after the other? And in circles around $0$ with the radii $1$ and $R$?
+++ Ours
*Touching.* Between parallel lines at the distance $a$, two reflections make a shift by $2a$ or $-2a$. So the images lie in two rows with steps of $2a$, both on the line through the raisin perpendicular to the mirrors, and they go to $\infty$. Going back, $\infty$ becomes the point of contact, and nowhere else do they crowd.

*Apart.* Around $0$ the reflection in the circle of radius $R$ is $x \mapsto \frac{R^2}{\bar x}$. The one with the radius $1$ and then this one give $x \mapsto R^2x$. So the images are $R^{2k}x$ and $\frac{R^{2k}}{\bar x}$ for all whole $k$. They crowd at $0$ and at $\infty$ and nowhere else, and $0$ and $\infty$ are images of each other in both circles. Going back, they become two points with the same property.
:::

:::piece two
:::

Three words, *crossing, touching, apart*, and for crossing mirrors the angle, decide whether it stops. One can read the case, and even the angle, from [one number made of the two radii and the distance](R:dev.geo.circles.number.six-beads-twice). But there is a difference between the last two cases that one does not see at once.

:::try speed
(a) The mirrors are the unit circle and the line $\operatorname{Re}x = 1$, which touches it. A raisin has $x = 1 + \frac1w$. Show that both reflections, one after the other, change $w$ to $w + 1$ or $w - 1$. How far from the point of contact is the image after $n$ such rounds, roughly?

(b) The mirrors are the unit circle and the line $\operatorname{Re}x = \frac54$. Find the two points at which the images crowd, and how much closer they come in one round.
+++ A hint
(a) What do the circle and the line become for $w = \frac1{x - 1}$? (b) The points are $a$ and $\frac1a$, and the line is in the middle between them.
+++ Another hint
(b) Look at the quotient $u = \frac{x - 1/2}{x - 2}$ on the circle and on the line.
+++ Ours
(a) The points with $\operatorname{Re}x = 1$ have $\operatorname{Re}w = 0$. The circle goes through $x = 1$ and $x = -1$ and becomes the line through $w = -\frac12$ perpendicular to the real axis. (Turning around the way we go from $x$ to $w$ uses a reflection in the unit circle around $1$ and one in the real axis.) Two reflections in these lines are a shift by $1$ or $-1$. So after $n$ rounds the image is at $1 + \frac1{w \pm n}$, and its distance from $1$ is about $\frac1n$.

(b) With $a \cdot \frac1a = 1$ and $a + \frac1a = \frac52$ we get $\frac12$ and $2$. For the quotient $u$ the circle becomes $|u| = \frac12$: check it at $x = 1$ and $x = -1$, and the circle of $u$ is symmetric to the real axis. The line becomes $|u| = 1$. So one round multiplies $u$ by $4$ or divides by $4$. Near $\frac12$ the number $u$ is almost a multiple of the distance from $\frac12$. So *in each round the images come about four times closer.*
:::

After ten rounds the image in (a) is still about a tenth away from its goal. In (b) it is about a million times closer than at the beginning. *Touching is the slow border between "it stops" and "it hurries".* Remember these two ways to vanish: like $\frac1n$, and like the powers of a number.

:::answer 1
Two round mirrors have three fates, and one gets to them by choosing which point is far away. **What does one see between round mirrors?**
:::

:::found
A round mirror treats circles, lines and mirrors as flat mirrors do. So two round mirrors are two lines through a point, two parallel lines, or two circles with one centre, seen from another place.
:::

# Electric images
@ What is an image good for?

On 2 September 1845 William Thomson wrote to George Boole about a new way to calculate with electricity: "[The leading principle is that of what may be called images.](https://mathshistory.st-andrews.ac.uk/Extras/Boole_Thomson_correspondence/)" He was twenty-one years old, and later he was called Lord Kelvin. His mirrors were metal balls, and his raisin was an electric charge.

We need only one rule from physics. A charge $q$ at a point has at the distance $d$ the *potential* $\frac qd$, in suitable units, and several charges add their potentials. In a piece of metal charges move until the potential is the same everywhere in it. We shall look for charges, real or imagined, that make the potential constant on balls.

:::try kelvin
A ball has the radius $1$ and the centre $0$. A charge $q$ stands at the point $p$ outside, at the distance $D > 1$ from $0$. Let $p'$ be the image of $p$ in the ball: on the same ray at the distance $\frac1D$. Which charge must one put at $p'$, so that both together have the potential $0$ on the whole surface of the ball?
+++ A hint
Compare the distances $|x - p|$ and $|x - p'|$ for $|x| = 1$. Compute their squares.
+++ Another hint
With the angle $\varphi$ at $0$ between $x$ and $p$ we have $|x - p|^2 = 1 + D^2 - 2D\cos\varphi$.
+++ Ours
$|x - p'|^2 = 1 + \frac1{D^2} - \frac2D\cos\varphi = \frac1{D^2}|x - p|^2$. So $|x - p| = D\,|x - p'|$ for all points of the surface. This quotient is the same everywhere. So with the charge $q'$ at $p'$ the potential is $\frac q{|x - p|} + \frac{q'}{|x - p'|} = \frac{q + Dq'}{|x - p|}$, and it is $0$ for $q' = -\frac qD$.
:::

So an image has a place *and a price*: the charge is divided by the distance from the centre, and changes its sign. If the ball is kept at the potential $0$, the metal acts outside exactly like a charge that sits at the place of the image. There is no charge there. But whoever stands outside cannot notice it.

Now take a single ball of radius $1$ and bring it to the potential $1$. A charge $1$ in its centre does this. So the ball carries the charge $1$. What do two balls carry, side by side?

:::try two_balls
Two balls of radius $1$ have centres $A$ and $B$ at the distance $D > 2$. Both shall have the potential $1$. Begin with a charge $1$ in each centre. This is wrong, because each charge disturbs the other ball. Repair it with images, and describe what you get.
+++ A hint
The charge in $A$ gives the ball $B$ too much potential. An image in $B$ removes it. But whom does this image disturb?
+++ Another hint
Follow only the charge from $A$. If a charge $q$ is at the distance $x$ from the centre of its own ball, on the side of the other one, then its distance from the other centre is $D - x$.
+++ Ours
The charge $1$ in $A$ has an image in $B$, the charge $-\frac1D$ at the distance $\frac1D$ from $B$. It restores $0$ on the ball $B$ for these two together. This charge disturbs $A$ and gets an image in $A$, and so on. So there is a chain of charges, by turns in $A$ and in $B$, with
$$x_0 = 0,\quad q_0 = 1,\qquad x_{k+1} = \frac1{D - x_k},\quad q_{k+1} = -\frac{q_k}{D - x_k} .$$
The charge $1$ in $B$ has the same chain, in the mirror. On the surface of $A$ the first chain has the potential $1$: the charge $q_0$ gives $1$, and then the pairs $q_1, q_2$ and $q_3, q_4$ and so on give $0$. The second chain gives $0$ there, by pairs $q_0, q_1$ and so on. So the sum is $1$, and the same holds for $B$.
:::

These are the images of one raisin between two round mirrors. The raisin sits in the centre of a ball, which is the image of $\infty$. As the balls stand apart, the images crowd at two points, and the charges become small like the powers of a number. So the sums have a limit. And far from the balls the potential goes to $0$. [Only one field of potentials](A:ana.potential.maximum) can be $1$ on both balls, go to $0$ far away and obey the law of electricity between. This is it.

:::piece balls
:::

:::try recurrence
Let $s_k = \frac1{|q_k|}$. Show that $s_{k+1} = D s_k - s_{k-1}$ with $s_0 = 1$, $s_1 = D$. What are the charges for $D = 3$? And if the balls touch, $D = 2$?
+++ A hint
Show first that $x_k = \frac{s_{k-1}}{s_k}$.
+++ Ours
$s_{k+1} = (D - x_k)s_k$. And $x_k = \frac1{D - x_{k-1}} = \frac{s_{k-1}}{s_k}$ for $k \ge 1$. So $s_{k+1} = Ds_k - s_{k-1}$.

For $D = 3$ we get $1, 3, 8, 21, 55, \dots$, every second Fibonacci number: from $F_{m+2} = F_{m+1} + F_m$ one gets $F_{m+2} = 3F_m - F_{m-2}$. For $D = 2$ we get $1, 2, 3, 4, 5, \dots$. So for touching balls the charges are $1, -\frac12, \frac13, -\frac14, \dots$ at the distances $0, \frac12, \frac23, \frac34, \dots$ from the centres.
:::

:::try ln_two
How much charge has each of two touching balls in all? Compare it with a single ball.
+++ A hint
Each ball holds the charges $q_0, q_2, q_4, \dots$ of one chain and $q_1, q_3, \dots$ of the other.
+++ Ours
Both chains have the same charges. So each ball has $q_0 + q_1 + q_2 + \dots = 1 - \frac12 + \frac13 - \frac14 + \dots = \ln2 \approx 0.693$. A ball that stands alone has $1$. So the neighbour takes away about $31$ per cent. *The logarithm of $2$ comes from two marbles.*
:::

For touching balls one has to be a little careful, since the images come so slowly to the point of contact, like $\frac1n$. The sum of all charges in one ball even depends on the order in which one adds them. The right order comes from balls that stand apart. For $D > 2$ the charge of each ball is $1 - \frac1{s_1} + \frac1{s_2} - \dots$, with signs that change and terms that become smaller. So after the term with $\frac1{s_n}$ the error is less than $\frac1{s_{n+1}} \le \frac1{n+2}$, for every $D \ge 2$ alike. So if $D$ goes to $2$, the charge goes to $1 - \frac12 + \frac13 - \dots = \ln2$. And on both balls, away from the point of contact, the potential is $1$. For $D = 3$ ten images give the charge with an error below a ten-thousandth. For $D = 2$ after ten images even the first decimal is not yet certain.

:::try crossing_balls
Now let the balls overlap, so that their surfaces cross at right angles. Then $D = \sqrt2$. How many charges does one need?
+++ A hint
Compute $s_0, s_1, s_2$ and $x_2$. Where is the last charge?
+++ Ours
$s_0 = 1$, $s_1 = \sqrt2$, $s_2 = \sqrt2 \cdot \sqrt2 - 1 = 1$, and $x_2 = \frac{s_1}{s_2} = \sqrt2$. So the third charge has the size $1$, and it sits at the distance $\sqrt2$ from $A$, in $B$. It is the charge with which the other chain begins! So the images close up. Three charges are enough: $1$ in $A$, $1$ in $B$, and $-\frac1{\sqrt2}$ in the middle between them, which belongs to both chains. On the ball $A$ the first gives $1$, and the two others cancel each other. In all it is $2 - \frac1{\sqrt2} \approx 1.293$.
:::

If the room outside the balls has the angle $180^\circ$ divided by a whole number where they cross, the chain ends, as it does here. Thomson says this in the same letter, even for three balls, and compares it with [the kaleidoscope](https://mathshistory.st-andrews.ac.uk/Extras/Boole_Thomson_correspondence/). If the balls touch or stand apart, the chain never ends. At other angles a charge can land outside the balls, and then the method says nothing. In the recurrence $s_{k+1} = Ds_k - s_{k-1}$ all three fates stand side by side: for $D < 2$ it swings, for $D = 2$ it grows by equal steps, for $D > 2$ it grows like powers.

:::found
An image has a place and a price. Between two balls the prices follow one simple rule, and their sum is the charge that the balls really carry. When the balls touch, it is $\ln2$.
:::

# Three mirrors
@ Can one fill everything, and nothing twice?

Take three mirrors now. Three flat ones can stand around a triangular room. In a tube with three strips of mirror one sees the whole plane full of triangles. For which triangles is it in order, as for $180^\circ$ divided by a whole number at one corner?

:::try flat_triangles
At each corner of the room the angle must be $180^\circ$ divided by a whole number, or images of the room overlap there, or lie on each other with the raisin in different places. Which triangles have only such angles?
+++ A hint
Solve $\frac1l + \frac1m + \frac1n = 1$ with whole numbers $l \le m \le n$.
+++ Ours
The largest of the three fractions is at least $\frac13$, so $l \le 3$, and $l = 1$ is impossible. For $l = 3$ all are $\frac13$. For $l = 2$ we need $\frac1m + \frac1n = \frac12$, so $(m - 2)(n - 2) = 4$, which gives $(3, 6)$ and $(4, 4)$. So there are three triangles, with the angles $60, 60, 60$, with $90, 45, 45$ and with $90, 60, 30$ degrees.
:::

With these three it is in order, as one sees when one draws their images. (The triangle with $120^\circ$, $30^\circ$, $30^\circ$ also fills the plane with its images, but each image shows two raisins.) Three triangles, and that is all. Flat mirrors have hardly any choice, because the angles of a triangle have the sum $180^\circ$. *Between round mirrors the sum may be smaller.* Then there are infinitely many kinds of rooms. We take the most extreme one: three mirrors that touch each other, with three angles $0$.

:::try circle_through
Three circles touch each other in three different points, and none contains another. Show that there is a circle that crosses all three at right angles. (Send a point of contact to infinity.)
+++ Ours
A reflection around a point of contact makes two of the circles into parallel lines, and the third becomes a circle between them that touches both. The line through its centre that is perpendicular to the two lines crosses all three at right angles. Going back, it becomes a circle or a line with the same property. It goes through all three points of contact: these are the point $\infty$ and the two points where the circle touches the lines. As the three points are not on one line, it is a circle. (If the points of contact lay on a line, this line would cross all three circles at right angles and contain their centres. Then the centres would be in a row. The distance of the two outer centres would be the sum of the two outer radii and the whole diameter of the middle circle, and the outer circles would not touch.)
:::

Now we choose the point at infinity as it suits us. One mirror is the line $\operatorname{Re}z = 0$, one the line $\operatorname{Re}z = 1$, and one the circle with the centre $\frac12$ and the radius $\frac12$. All three touch: the lines at $\infty$, and the circle touches them in $0$ and $1$. And all three cross the real line at right angles. So every reflection in them carries the real line to itself. A point above it stays above it for ever. The *room* consists of the points above the real line with $0 < \operatorname{Re}z < 1$ that lie outside the circle. It has three corners, $0$, $1$ and $\infty$, all of them on the edge of the world.

:::piece room
:::

Do the images of the room overlap? Do they fill all of the upper half plane? Both answers are short, and the first is one of the most useful thoughts about mirrors. We need one term. A chain of reflections in which no mirror is used twice in a row is called a *word*, and the mirrors in it are its letters.

:::try ping_pong
Let mirrors $M_1, \dots, M_n$ be given, circles or lines, and for each one choose a side, called *behind* the mirror. Suppose that no point is behind two mirrors. The room $R$ consists of the points that are neither on a mirror nor behind one. Show that every word that is not empty carries every point of $R$ to a point behind the mirror that was used last. Conclude that different words carry $R$ to sets without common points.
+++ A hint
Where does the first reflection carry $R$? Where does the second one carry what is behind the first mirror?
+++ Another hint
If two different words carry points of $R$ to the same place, undo one of them.
+++ Ours
A reflection exchanges the two sides of its mirror. A point of $R$ is before the first mirror, so it gets behind it. A point behind one mirror is not behind any other, and it is not on another one either (near a point on a mirror there are points behind it, and near a point behind the first mirror all points are behind this one). So it is before the next one, and gets behind it. So it goes on. The point is always behind the mirror that was used last.

Let two different words carry points $x, y \in R$ to the same point. First apply one word to $x$ and then the other one backwards. The result is $y$. In this chain cross out two equal reflections that stand side by side, as long as there are some. As the words are different, something remains. (If all vanished, the second word would be the first.) So a word that is not empty carries $x \in R$ to $y \in R$, but it ends behind a mirror. This is impossible.
:::

The thought is called *ping-pong*. It never asks how many mirrors there are or how the images look. It only needs places to which one can be hit, which do not overlap. In our case these are the left half plane, the half plane to the right of $\operatorname{Re}z = 1$, and the disc. So every image of the room is a new one, and all rooms together are like a tree: from each room three doors lead to three others, and no way leads back but the one by which one came.

Do the rooms leave holes?

:::try height
Show that each word in the three reflections has the form
$$z \mapsto \frac{az + b}{cz + d} \quad\text{or}\quad z \mapsto \frac{a\bar z + b}{c\bar z + d}$$
with whole numbers and $ad - bc = \pm1$, and that the image of $z = x + iy$ has the height $\frac y{|cz + d|^2}$ above the real line.
+++ A hint
The three reflections are $z \mapsto -\bar z$, $z \mapsto 2 - \bar z$ and $z \mapsto \frac{\bar z}{2\bar z - 1}$.
+++ Ours
The first two are clear. For the third, $\frac12 + \frac{1/4}{\bar z - \frac12} = \frac{\bar z/2}{\bar z - \frac12} = \frac{\bar z}{2\bar z - 1}$. Their coefficients are whole, with $ad - bc = -1$. Putting one such map into another multiplies the matrices of the coefficients, so they stay whole, and the numbers $ad - bc$ are multiplied.

The imaginary part of $\frac{az + b}{cz + d} = \frac{(az + b)(c\bar z + d)}{|cz + d|^2}$ is $\frac{(ad - bc)y}{|cz + d|^2}$. With $\bar z$ in the place of $z$ the sign of $y$ changes. All our maps keep the upper half plane, so the height is positive, and it is $\frac y{|cz + d|^2}$.
:::

:::try climb
Show that every point $z$ above the real line has an image in the room or on its mirrors.
+++ A hint
Look for the image that is as high as possible. Why is there one?
+++ Another hint
What does the reflection in the circle do to the height of a point inside it?
+++ Ours
An image is at least as high as $z$ only if $|cz + d| \le 1$. As $|cz + d| \ge |c|y$, only finitely many whole $c$ are possible, and for each of them finitely many $d$. So there is a greatest height. Take an image $w$ with this height. The reflections in the two lines keep the height. With them bring $w$ into the strip $0 \le \operatorname{Re}w \le 1$. If $w$ were inside the circle, then $|2\bar w - 1| < 1$, and the reflection in the circle would divide the height by $|2\bar w - 1|^2$, so make it greater. This is impossible. So $w$ is in the room or on a mirror.
:::

:::law Three touching mirrors
The images of the room, with its walls, fill the whole upper half plane. Two different images have only points of their walls in common. So a raisin in the room has exactly one image in each of them.
:::

The images of a raisin do not crowd inside the half plane. Above a given height only finitely many pairs $c, d$ are possible, as in the last task. Two words with the same $c, d$, or with $-c, -d$, differ by a shift by a whole number, perhaps with a reflection of the plane in $\operatorname{Re}z = 0$ at the end. So in a bounded piece above this height there are only finitely many images. The rooms become smaller and smaller towards the real line. For somebody who lives in this half plane they are not. If one measures lengths there so that the reflections change nothing, which means [divided by the height](A:geo.hyperbolic.half-plane), all rooms are equal, and each has [the area $\pi$](A:geo.hyperbolic.area). The edge is infinitely far away. *What looks like a crowd at the edge is only distance.*

:::found
Three mirrors that touch each other show a world that is full and in order: each place lies in one room or on a wall, and the raisins come together only at the edge. That nothing is covered twice follows from ping-pong. That nothing is left out follows from climbing.
:::

# Every number has an address
@ What is written on the edge?

The rooms fill the half plane, and at their feet lies the real line. The first room has the corners $0$, $1$ and $\infty$. The next one, behind the round mirror, has the corners $0$, $1$ and the image of $\infty$, which is $\frac12$. It has two new walls: the half circles over the intervals from $0$ to $\frac12$ and from $\frac12$ to $1$. Behind each of them there is a further room with one new corner. Which numbers are these?

:::try mediant
A wall is a half circle over the interval from $\frac pq$ to $\frac rs$, with whole numbers $q, s \ge 1$ and $qr - ps = 1$. Show that the room below it has as its new corner the *mediant* $\frac{p + r}{q + s}$, and that the numbers $q(p + r) - p(q + s)$ and $(q + s)r - (p + r)s$ are $1$ again.
+++ A hint
The map $f(z) = \frac{rz + p}{sz + q}$ carries $0$ and $\infty$ to $\frac pq$ and $\frac rs$. It carries the wall $\operatorname{Re}z = 0$ to our wall. Where does it carry the two rooms on both sides of $\operatorname{Re}z = 0$?
+++ Another hint
Suppose you know that $f$ carries the room on the left of $\operatorname{Re}z = 0$, with the corners $0, \infty, -1$, to the room above our wall. What follows for the other one, by reflection?
+++ Ours
$f$ has the determinant $rq - ps = 1$. It keeps the upper half plane, circles and lines, and angles. It carries $1$ to $\frac{p + r}{q + s}$ and $-1$ to $\frac{p - r}{q - s}$.

Suppose that $f$ carries the room with the corners $0, \infty, -1$ to the room above the wall. The room with the corners $0, \infty, 1$ is its image in the wall $\operatorname{Re}z = 0$. So $f$ carries it to the image of the upper room in our wall, and this is the room below. Its third corner is $f(1)$, the mediant.

For the first wall, from $\frac01$ to $\frac11$, we have $f(z) = \frac z{z + 1}$ with $f(-1) = \infty$, so the assumption holds. From one wall we get to the next, for example from $\frac pq$ to $\frac{p + r}{q + s}$, by $g(z) = f\bigl(\frac z{z+1}\bigr)$, which carries $0$, $\infty$, $-1$ to $\frac pq$, $\frac{p + r}{q + s}$ and $\frac rs$. These are the corners of the room above this wall. For the other wall take $f(z + 1)$, which carries $0, \infty, -1$ to $\frac{p + r}{q + s}, \frac rs, \frac pq$. So the assumption holds for all walls.

Finally $q(p + r) - p(q + s) = qr - ps = 1$, and the other one in the same way.
:::

So the corners come from adding above and below, the way in which one should not add fractions. The first are $\frac12$, then $\frac13$ and $\frac23$, then $\frac14, \frac25, \frac35, \frac34$. [On these neighbours](A:geo.lattice.farey) there is much more to say. We ask what the mirrors make of them.

:::try smallest
Let $\frac pq < \frac uv < \frac rs$ with $qr - ps = 1$ and $v \ge 1$. Show that $v \ge q + s$. Conclude that every fraction strictly between $0$ and $1$ is a corner of a room, and that every irrational number between $0$ and $1$ lies under infinitely many walls.
+++ A hint
Compute $q(rv - us) + s(uq - pv)$.
+++ Ours
$q(rv - us) + s(uq - pv) = v(qr - ps) = v$. Both brackets are whole and positive, because $\frac uv$ lies strictly between. So $v \ge q + s$.

Go down from the first wall and always take the interval that contains the number $\frac uv$. In each step a denominator is replaced by the larger number $q + s$, so $q + s$ grows by at least $1$. As it cannot be greater than $v$, the way ends. It can end only because $\frac uv$ is the new corner. An irrational number is never a corner, so its way never ends.
:::

So a number between $0$ and $1$ has an *address*: the word of the letters $L$ and $R$ that says at each corner whether one goes to the left or to the right. For a fraction the word is finite.

:::piece address
:::

:::try short_search
Which fraction with the smallest denominator lies strictly between $0.7$ and $0.72$? Use the address.
+++ A hint
Go down as long as both numbers lie on the same side of the new corner.
+++ Ours
$\frac12$: both are to the right. Between $\frac12$ and $1$ comes $\frac23$: both to the right. Then $\frac34$: both to the left. Between $\frac23$ and $\frac34$ comes $\frac57 = 0.714\dots$, and it lies between them. All fractions between $0.7$ and $0.72$ lie between $\frac23$ and $\frac34$, so by the last task their denominators are at least $7$. So $\frac57$ is the one with the smallest denominator, and it is the only one with this denominator, since $\frac47$ and $\frac67$ lie elsewhere.
:::

Look at the address of an irrational number and count how often the same letter comes in a row. The word $LLLLLL\,R\dots$ begins with a run of six.

:::try runs
Let $0 < x < 1$ be irrational and $x = \frac1{a_1 + x_1}$ with a whole number $a_1 \ge 1$ and $0 < x_1 < 1$. Show that the address of $x$ begins with $a_1 - 1$ letters $L$ and then one $R$, and that after it comes the address of $x_1$ with $L$ and $R$ exchanged.
+++ A hint
Which corners does one meet if one always goes to the left?
+++ Another hint
Which map carries the interval from $\frac1{a_1 + 1}$ to $\frac1{a_1}$ to that from $0$ to $1$, and rooms to rooms?
+++ Ours
Going left from the wall over $0$ and $1$ one meets the corners $\frac12, \frac13, \frac14, \dots$. We have $\frac1{a_1 + 1} < x < \frac1{a_1}$. So $x$ is to the left of $\frac12, \dots, \frac1{a_1}$, which are $a_1 - 1$ corners, and to the right of the next one, $\frac1{a_1 + 1}$. Then one is under the wall from $\frac1{a_1 + 1}$ to $\frac1{a_1}$.

The map $z \mapsto \frac1{\bar z} - a_1$ carries this interval to the one from $0$ to $1$ and exchanges left and right. It is made of whole numbers and carries mediants to mediants: from $\frac pq$ one gets $\frac{q - a_1p}p$, and adding above and below may be done before or after. So the corners under this wall go to the corners under the first wall, and $x$ goes to $x_1$.
:::

So one can go on: $x_1 = \frac1{a_2 + x_2}$, and so on. This is the *continued fraction* of $x$, with the digits $a_1, a_2, a_3, \dots$, by which [every number gets a name in whole numbers](R:dev.nt.approx.convergents.name-for-every-number).

:::law The address
Let $0 < x < 1$ be irrational with the continued fraction digits $a_1, a_2, a_3, \dots$. Then the address of $x$ consists of $a_1 - 1$ letters $L$, then $a_2$ letters $R$, then $a_3$ letters $L$, and so on by turns.
:::

So a light ray that falls to the number $x$ between the three mirrors tells the continued fraction of $x$: one counts how often it turns around the same corner. For $\pi - 3$ the digits are $7, 15, 1, 292, 1, \dots$, and the address is six times $L$, fifteen times $R$, once $L$, and then $292$ times $R$.

:::try long_run
After a certain wall the address of $x$ has $a$ equal letters in a row, so that one goes round the corner $\frac pq$ all the time. Show that then $\bigl|x - \frac pq\bigr| < \frac1{aq^2}$. What does the run of $292$ say about $\pi$?
+++ A hint
Each step round the corner $\frac pq$ adds $q$ to the other denominator.
+++ Ours
Let the wall before the run have the ends $\frac pq$ and $\frac rs$. After $a$ steps the other end has the denominator $s + aq$, and the length of the interval is $\frac1{q(s + aq)} < \frac1{aq^2}$. $x$ lies in it.

For $\pi - 3$ the corner before the run of $292$ is the one at which one took the single $L$. After $6$ times $L$ one is between $0$ and $\frac17$, after $15$ times $R$ between $\frac{15}{106}$ and $\frac17$, and the next corner is $\frac{16}{113}$. One goes to its left once, so it becomes the right end. Then comes the run of $292$ to the right, and the right end $\frac{16}{113}$ stays. So $\pi$ differs from $3 + \frac{16}{113} = \frac{355}{113}$ by less than $\frac1{292 \cdot 113^2}$, which is less than $0.0000003$.
:::

And the other way round: the number that is hardest to reach by fractions should have no long runs at all. Its address is $RLRLRL\dots$, all digits are $1$, and it is $\frac{\sqrt5 - 1}2 = 0.618\dots$, the smaller number of the golden ratio. Its corners are $\frac12, \frac23, \frac35, \frac58, \dots$, with Fibonacci numbers above and below. [Hurwitz's theorem](A:nt.continued-fractions.hurwitz) makes this precise. So the most famous irrational number is the one whose light ray never circles round a corner.

A number that is not between $0$ and $1$ is first brought there by reflections in the two lines. So each real number has an address. (The whole numbers come to $0$ or $1$, and their address has no letters.)

:::answer 2
Three touching mirrors fill a half plane, and on its edge stand all real numbers, each with its address. **What does one see between round mirrors?**
:::

:::found
The corners of the rooms are the fractions. The way from room to room towards a number is its continued fraction, and a long stay at a corner is a good fraction.
:::

# Mirrors apart
@ What is left if the walls do not meet?

Pull the three mirrors apart. They are three circles of radius $1$ whose centres form an equilateral triangle with the side $d > 2$. No two of them meet any more. Behind a mirror is now the inside of its disc, and the room is everything outside the three discs. Ping-pong works as before: different words give rooms without common points. So the raisin has infinitely many images, one for each word. But where do they crowd now?

Call the discs $D_1, D_2, D_3$. In $D_1$ one sees the images of $D_2$ and $D_3$. In each of them one sees two smaller discs, and so on. For a word such as $1\,3\,2$, without two equal neighbours, let $D_{132}$ be the image of $D_2$ in the mirror $3$, and this again in the mirror $1$. It lies in $D_{13}$, and this in $D_1$.

:::piece dust
:::

:::try shrink
Show that a disc with a word of $n$ letters has at most the diameter $2k^{n-1}$ with $k = \frac1{(d-1)^2}$.
+++ A hint
For a mirror with the centre $c$ and the radius $1$ we have $|x' - y'| = \frac{|x - y|}{|x - c||y - c|}$.
+++ Ours
A disc with a word is made from one of the three discs by $n - 1$ reflections. Each time one reflects points that lie in *another* of the three discs. Such points have at least the distance $d - 1$ from the centre of the mirror. So by the formula each reflection multiplies distances by at most $\frac1{(d - 1)^2} = k$. The first disc has the diameter $2$.
:::

As $d > 2$, we have $k < 1$. So the discs in a chain $D_1 \supset D_{13} \supset D_{132} \supset \dots$ shrink to a single point. All these points together we call the *dust*.

:::law Dust between mirrors
Let the three mirrors have the radius $1$ and centres at the distances $d > 2$. Each infinite word without two equal neighbours belongs to exactly one point of the dust, and different words belong to different points. The images of a raisin in the room crowd exactly at the points of the dust. Every point of the plane that is not in the dust lies in an image of the room or on an image of a mirror.
:::

:::try dust_proof
Prove the law.
+++ A hint
For the last sentence: take a point that is not in the room and go home, by reflecting again and again in the mirror behind which it is.
+++ Ours
*Points and words.* The closed discs of a chain are nested and their diameters go to $0$. So they have exactly one common point. Two different infinite words have a first place at which they differ. There the discs are images, by the same reflections, of two different ones of the three discs. These have no common point, so the points of the dust are different.

*The crowd.* The image of the raisin for a word lies behind the mirror that was used last, and in the disc whose word one gets by reading the reflections from the last one back to the first. For each $n$ only finitely many words are shorter than $n$, and all other images lie in the discs with $n$ letters. So the images can crowd only at points that lie in such closed discs for every $n$, and this is the dust. Each point of the dust is reached: in each disc of its chain there are images of the raisin.

*Going home.* Let $z$ be a point of the plane that is on no image of a mirror. If it is not in the room, it is behind exactly one mirror. Reflect it there. If the result is in the room, stop. If not, it is behind one of the other two, because it is now before the mirror just used. Go on. If this ends, $z$ lies in an image of the room. If it does not end, $z$ lies in a disc with $n$ letters for each $n$, so in the dust.
:::

The way home is the way in which we climbed between three touching mirrors. There every point came home, because the height forbade an infinite way. Here some points never come home, and these are the dust. (If the point $\infty$ is reached on the way, this is home, too: it lies in the room.)

How much is it? It has as many points as there are infinite words, so [more than one can count](A:set.size.continuum). And yet it is thin.

:::try thin
Let $d = 3$. Show that for each $\varepsilon < 2$ the dust can be covered by at most $\frac{12}{\sqrt{\varepsilon}}$ discs of diameter at most $\varepsilon$. How many would one need for a segment of the length $1$?
+++ A hint
How many words of $n$ letters are there? How large are their discs?
+++ Ours
There are $3 \cdot 2^{n-1}$ words with $n$ letters, and with $k = \frac14$ the discs have at most the diameter $2 \cdot 4^{-(n-1)}$. Choose $n \ge 2$ as the first number with $2 \cdot 4^{-(n-1)} \le \varepsilon$. Then $2 \cdot 4^{-(n-2)} > \varepsilon$, so $4^{n-1} < \frac8\varepsilon$ and $2^{n-1} < \sqrt{\frac8\varepsilon}$. So the number of discs is less than $3\sqrt8\,\varepsilon^{-1/2} < \frac{12}{\sqrt\varepsilon}$, since $3\sqrt8 < 9$.

For a segment one needs at least $\frac1\varepsilon$. For $\varepsilon = 0.0001$ this is $10\,000$, and for the dust at most $1200$ are enough.
:::

One says that the dust has at most the dimension $\frac12$, half of that of a line, because the number of discs grows at most like $\varepsilon^{-1/2}$. [Dimensions that are not whole](A:ana.fractals.self-similar) are common among such sets. The farther apart the mirrors are, the thinner is the dust. If one pushes them together until they touch, the dust closes to a circle, the one that crosses all three at right angles. *The real line with all its numbers is dust whose grains have come together.*

:::found
Between separate mirrors the images crowd at a dust. Each grain has an infinite word as its address, and it is the place from which one never comes home.
:::

# The newest mirror
@ First or last, does it matter? And where does the order end?

Let chance decide. Three mirrors stand apart as before, and a raisin lies in the room. Throw a die again and again, and let $m_1, m_2, m_3, \dots$ be the mirrors that come, each with the probability $\frac13$. Two people keep a raisin each.

The first person reflects the raisin where it lies: after the throw $m_n$ it goes to $\sigma_{m_n}$ of its old place. The second person puts the new mirror at the *beginning* of the chain: after $n$ throws the raisin is at $\sigma_{m_1}\sigma_{m_2}\cdots\sigma_{m_n}(x)$. So $\sigma_{m_n}$ is carried out first, and $\sigma_{m_1}$ last.

:::piece die
:::

:::try same_law
Show that after $n$ throws both raisins have the same probabilities: for each place the first one is there with the same probability as the second one. And yet the first one never comes to rest. What will the second one do?
+++ A hint
Is a sequence of throws read backwards less probable? And where is the first raisin after a throw of $1$, if it does not come back to where it was before?
+++ Ours
The first raisin is at $\sigma_{m_n}\cdots\sigma_{m_1}(x)$, the second at $\sigma_{m_1}\cdots\sigma_{m_n}(x)$. The sequences $m_1, \dots, m_n$ and $m_n, \dots, m_1$ have the same probability. So both have the same distribution after each single $n$.

The images of $x$ stay at a certain distance from the three mirrors, since they crowd only at the dust, and no grain of the dust lies on a mirror. So each throw moves the first raisin across a mirror, by more than a fixed distance. It cannot come to rest. The second one is carried by $\sigma_{m_n}$, then by $\sigma_{m_{n-1}}$, and in the end by the mirrors that came first. These do not change any more. So it stays in the discs that belong to the first letters, and one expects that it comes to rest at a point of the dust.
:::

There is something to prove, because equal neighbours cancel each other. If the die shows $1, 3, 3, 1$, the second raisin is back where it began.

:::try drift
Cross out equal neighbours, so that a word without equal neighbours remains. Show that its length grows by $1$ with the probability $\frac23$ and becomes smaller by $1$ with the probability $\frac13$, as long as it is not empty. Conclude that the second raisin comes to rest with probability $1$.
+++ A hint
What does the law of large numbers say about the length?
+++ Another hint
When does the first letter of the word change for the last time?
+++ Ours
The next letter is equal to the last letter of the word with the probability $\frac13$. Then both vanish. Otherwise the word becomes longer. From the empty word it always becomes longer.

So the length after $n$ throws is at least as large as a sum of $n$ independent steps, $+1$ with the probability $\frac23$ and $-1$ with the probability $\frac13$. By the [strong law of large numbers](A:prob.martingales.strong-law) this sum divided by $n$ goes to $\frac13$, with probability $1$. So the length goes to infinity. For each $j$ it is then larger than $j$ from some moment on, and from this moment the first $j$ letters stay. So the raisin stays in a disc with $j$ letters, and these become as small as one likes.
:::

:::try first_letter
The first throw shows $1$. With which probability does the second raisin come to rest behind the mirror $1$?
+++ A hint
Let $h$ be the probability that a word with one letter ever becomes empty. Find an equation for $h$.
+++ Another hint
In the next step it vanishes, or it has two letters, and then it has to lose both.
+++ Ours
$h = \frac13 + \frac23h^2$, because from two letters one has to come to one, and then to none, each time with the probability $h$. So $2h^2 - 3h + 1 = 0$, and $h = \frac12$ or $h = 1$. As the length goes to infinity with a positive drift, $h$ is not $1$: otherwise the word would be empty again and again. So $h = \frac12$.

With the probability $\frac12$ the first letter $1$ stays for ever. Otherwise the word is empty at some time, everything begins again, and by symmetry the final first letter is $1$ with the probability $\frac13$. Together this is $\frac12 + \frac12 \cdot \frac13 = \frac23$. So one can guess the resting place from the first throw, and be right twice in three times.
:::

The order of a chain is easy to overlook. *Whoever carries out the newest reflection last wanders for ever, and whoever carries it out first comes to rest in the dust.* At each single moment nobody can tell them apart by probabilities.

## Where the order ends

Ping-pong needs places that do not overlap. What happens if the mirrors cross?

:::try bad_angle
Two mirrors of a room cross at a corner with the angle $\frac pq \cdot 180^\circ$, in lowest terms and with $p \ge 2$. Show that near this corner images of the room overlap. What happens if the angle is an irrational part of $180^\circ$?
+++ Ours
Send the second common point of the two mirrors to infinity. Then they are two lines, and a raisin in the room near the corner has $2q$ images by these two mirrors alone, and $p \ge 2$ of them stand between the two lines. They have the same distance from the corner as the raisin. So close to the corner they are in the room. The word that carries the raisin to another place in the room carries the room to an image that overlaps it, or that lies exactly on it with the raisin in another place. For an irrational part the images of the raisin come as close as one likes to each point of a circle around the corner. No room can be told from the others any more.
:::

So with three round mirrors one may have angles like $90^\circ$, $60^\circ$ and $0^\circ$, and all fits. With $72^\circ$ at one corner the images of the room lie on top of each other. If the angle is changed by a hair, a finite number of images can become an infinite one. No eye can see this from the first few images.

There is a second limit. Three circles that touch from outside have a circle that crosses all three at right angles, and all images crowd there. Four mirrors have such a circle only by chance. So with four mirrors, even mirrors that only touch need not close their dust to a smooth curve. Take four coins that touch each other, one of them perhaps around the others. For each three of them there is [a circle that crosses all three at right angles](R:dev.geo.circles.radii.never-a-quarter). Take these four circles as mirrors. Each one leaves three coins in their places and carries the fourth to the other place where a coin touches the three. So the images of the four coins are the well-known picture in which one fills the gaps between coins with smaller and smaller coins.

:::piece coins
:::

Take away from the large coin the insides of all the others. What is left is the crowd of these four mirrors. Its dimension is $1.3056867\dots$, more than a line and less than a surface. In 2024 Polina Vytnova and Caroline Wormell [computed it to 128 decimals](https://arxiv.org/abs/2406.04922), with a proof for all of them. No formula for this number is known.

:::try count_coins
In the picture that begins with the curvatures $-1, 2, 2, 3$ (one over the radius) there are $3328$ coins with a curvature of at most $1000$ inside the large one, and $67\,166$ with at most $10\,000$. Compare the growth with the dimension.
+++ A hint
If the number grows like $T^\delta$, what is the quotient?
+++ Ours
$\frac{67\,166}{3328} \approx 20.18$, and $10^{1.3057} \approx 20.2$. If one goes on to $100\,000$, one counts $1\,359\,170$ coins, and the next quotient is $20.24$. So a tenfold bound gives about twenty times as many coins. (Alex Kontorovich and Hee Oh [proved](https://arxiv.org/abs/0811.2236) that the number of coins, divided by $T^\delta$ with the dimension $\delta$, has a positive limit.)
:::

:::found
If the newest reflection is carried out last, the raisin wanders. If it is carried out first, the raisin comes to rest. Mirrors that cross at a bad angle cover everything many times. And already for four touching mirrors nobody knows a formula for the size of the crowd.
:::

# Your turn
@ Which mirror would you take?

Four problems without a name for the method.

:::try two_coins
Two mirrors are circles of radius $1$ with the centres $0$ and $3$. At which two points do the images of a raisin crowd? By which factor do they come closer in one round, that is, after one reflection in each mirror?
+++ A hint
The points are images of each other in both circles. By symmetry their sum is $3$.
+++ Another hint
Use $u = \frac{x - a}{x - b}$ with the two points $a < b$. On each circle $|u|$ is constant.
+++ Ours
$ab = 1$ and $a + b = 3$ give $a = \frac{3 - \sqrt5}2$ and $b = \frac{3 + \sqrt5}2$. With the golden ratio $\varphi = \frac{1 + \sqrt5}2$ these are $\varphi^{-2}$ and $\varphi^2$. (For the circle around $3$ the product is $(3 - a)(3 - b) = 9 - 9 + 1 = 1$, as it must be.)

At $x = 1$ we have $u = \frac{1 - \varphi^{-2}}{1 - \varphi^2} = -\varphi^{-2}$, and at $x = 2$, on the other circle, $u = \frac{2 - \varphi^{-2}}{2 - \varphi^2} = -\varphi^2$, by symmetry. So $|u| = \varphi^{-2}$ on the first circle and $\varphi^2$ on the second. One round multiplies $u$ by the square of the quotient, $\varphi^8 \approx 46.98$, or divides by it. Near the crowd points the images come about $47$ times closer in each round. The charges on two balls with $D = 3$ sit at $0, \frac13, \frac38, \frac8{21}, \dots$ from their centres, and these numbers go to $\varphi^{-2} = 0.3819\dots$
:::

:::try modular
Three mirrors are $\operatorname{Re}z = 0$, $\operatorname{Re}z = \frac12$ and the unit circle $|z| = 1$. The room lies between the lines, above the circle and above the real line. Which angles has it? Show that the room with the corners $0, 1, \infty$ consists of six images of this one, and that the images of the small room do not overlap.
+++ A hint
Draw in the large room the circles and lines that exchange two of its corners and leave the third.
+++ Another hint
An overlap of two small rooms would carry over to the large room. What can a word in the three new reflections do to the large room?
+++ Ours
The line $\operatorname{Re}z = 0$ crosses the unit circle at $i$ at a right angle. The line $\operatorname{Re}z = \frac12$ crosses it at $\varrho = \frac12 + \frac{\sqrt3}2i$. There the radius has the direction $60^\circ$, so the arc towards $i$ leaves in the direction $150^\circ$, and the line goes up in the direction $90^\circ$. So the angle is $60^\circ$. The angle at $\infty$ is $0$.

*Six pieces.* The large room $T$ has three axes of symmetry: $\operatorname{Re}z = \frac12$ exchanges $0$ and $1$ and leaves $\infty$. The unit circle exchanges $0$ and $\infty$ and leaves $1$. The circle $|z - 1| = 1$ exchanges $1$ and $\infty$ and leaves $0$. All three go through $\varrho$, and they carry $T$ to itself, since a triangle of this kind is given by its three corners. They cross at $60^\circ$ and cut $T$ into six sectors around $\varrho$. One of them is the room between $\operatorname{Re}z = 0$, $\operatorname{Re}z = \frac12$ and the unit circle. The reflections in $\operatorname{Re}z = \frac12$ and in the unit circle carry it around $\varrho$ to all six.

*No overlap.* The three walls of $T$ are the line $\operatorname{Re}z = 0$ and its images in the six motions, so the reflections in them belong to the words of the small room. Conversely, let $g$ be a word in the three new reflections. It carries $T$ to one of the images of $T$ under the old words: this is true for the two that keep $T$ and for the reflection in $\operatorname{Re}z = 0$, and with $\sigma_{g(M)} = g\sigma_Mg^{-1}$ it carries over to longer words. So $g$ is an old word times a map that carries $T$ to itself and is a product of our reflections. Such a map permutes the three corners, and it is known from them. So it is one of the six motions, and these carry the small room to six different sectors. Two images of the small room that overlap lie in the same image of $T$, by the law of three touching mirrors, and in the same sector of it. So they are equal.
:::

:::try inner_circle
Three mirrors of radius $1$ have centres at the distance $d > 2$ from each other. Show that all points of the dust lie on one circle, and find its radius.
+++ A hint
Is there a circle that all three reflections carry to itself?
+++ Ours
A circle around the middle $m$ of the triangle with the radius $\varrho$ crosses the three mirrors at right angles if $\varrho^2 + 1 = \frac{d^2}3$, since the centres have the distance $\frac d{\sqrt3}$ from $m$. As $d > 2$, we have $\frac{d^2}3 > \frac43$, so there is such a $\varrho = \sqrt{\frac{d^2}3 - 1}$. Each reflection carries this circle $K$ to itself. Put a raisin on $K$, in the room (the part of $K$ between two mirrors is there). All its images lie on $K$. They crowd at every point of the dust. As $K$ is closed, the dust lies on $K$. For $d = 2$ we would get $\varrho = \frac1{\sqrt3}$, and this is the circle through the three points of contact.
:::

:::try even_odd
A raisin lies in the room between mirrors as in ping-pong. Paint an image white if it comes from an even number of reflections, and black if from an odd number. Why is no image both? Show with two flat mirrors that without ping-pong an image can be both, for a raisin that lies on no mirror.
+++ A hint
For the second part, look for a raisin that lies on an image of a mirror.
+++ Ours
Under the condition of ping-pong each image of a raisin belongs to exactly one word without equal neighbours, because different words carry the room to sets without common points. Crossing out two equal neighbours does not change whether the number of reflections is even or odd. So the colour is determined.

Take two flat mirrors at the angles $0$ and $72^\circ$, and a raisin at the angle $36^\circ$, in the middle. The images are at $\pm36^\circ + k \cdot 144^\circ$. The images from even numbers of reflections are at $36^\circ + k \cdot 144^\circ$, those from odd numbers at $-36^\circ + k \cdot 144^\circ$. For $k = 3$ the second is $396^\circ$, so $36^\circ$. So the raisin itself is also reached by an odd number of reflections: it lies on an image of a mirror.
:::

## Still open

**Denominators without long runs.** Every fraction is a corner between three touching mirrors, and its address has runs. For the denominator $6$ the fractions $\frac16$ and $\frac56$ have the digits $6$ and $1, 5$. (We write the last digit so that it is not $1$.) So with $\frac56$ no digit is greater than $5$. In 1971 Stanisław Zaremba supposed that a fixed bound is enough for all denominators, and that the bound $5$ will do: *for each $q$ there is a fraction $\frac pq$ in lowest terms with all digits at most $5$.* We have tried all $q$ up to $5000$, and it is true there. [Jean Bourgain and Alex Kontorovich](https://arxiv.org/abs/1107.3776) proved that some fixed bound is enough for almost all denominators, in the sense that the share of the exceptions goes to $0$. In 2026 two more proofs were announced. In March [Ilya Shkredov](https://arxiv.org/abs/2603.14116) posted a proof that one fixed bound is enough for all prime denominators. In May [Xin Zhang](https://arxiv.org/abs/2605.02518) announced a proof that one bound is enough for all denominators. Shkredov, too, [has said](https://mathematics.stanford.edu/events/some-results-korobov-and-larcher-and-zarembas-conjecture) that his method, together with results of J. Tang and Zhang, gives all denominators. When we wrote this, we found no independent check. The bound $5$ remains open in any case.

**The size of the crowd.** For the four mirrors of the coins there is a number with $128$ proved decimals and no formula. The decimals do not show whether it is a fraction.

:::answer 3
You have raisins, charges, numbers, dust and dice. **What does one see between round mirrors?**
:::

:::ours
One sees the same few things again and again, made smaller. How small, and where they crowd, depends first on how the mirrors meet. Two that cross give finitely many images or a whole circle full of them. Two that touch give images that come to one point as slowly as $\frac1n$. Two that stand apart give images that rush to two points like the powers of a number. One can choose which point is far away, and then each of these is a simple picture with lines or with circles around one centre.

With three mirrors or more the images are words. If the places behind the mirrors do not overlap, different words show different rooms, and nothing is covered twice. The rooms leave out only the places with an infinite word and, if mirrors touch, the corners. For three touching mirrors both together are a full circle, on which one finds all real numbers: the fractions are the corners, and for every other number the word is its continued fraction. For separate mirrors they are dust. And an image is more than a sight: it can carry a charge, and then the sum over all images is something that one can measure.
:::

:::found
A few mirrors and the question of how they meet are enough to come from a raisin to the logarithm of $2$, to the fractions and to a dust of half a dimension, and from there to numbers for which nobody knows a formula.
:::
