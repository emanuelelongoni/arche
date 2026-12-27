---
id: dev.geo.infinity.cross-ratio.the-car
title: What does a photograph of a plane keep?
status: draft
commission: the reading "what-photograph-keeps" of the inquiry "projective" in docs/proposals/levels, lane geometry of docs/commissions/first-readings/README.md
checks: dev.geo.infinity.cross-ratio.the-car/checks/
mathematics: dev.geo.infinity.cross-ratio.the-car/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A car has broken down on a long straight road. Along the road there is a post every $50$ metres. The driver sends [a photograph][^photo]. On it the first three posts are at $0$, $15$ and $24$ millimetres, measured along the road in the picture, and the car is at $40$ millimetres.

[^photo]: ![photo]
  The road in the photograph, with the first three posts and the car. Above is the horizon, and on the right the other edge of the road.

Nobody knows where the camera stood, how high it was, or how far it zoomed in. We only trust that it does not bend straight lines, and that the road is straight. How far is the car from the first post?

:::write guess line
Guess the distance in metres. If you think that something is missing, say what.
:::

## What the photograph does not keep

The second post stands in the middle between the first and the third. In the picture the middle between $0$ and $24$ is $12$, and the post is at $15$. So a photograph need not keep midpoints. It need not keep ratios either, and nothing says that a millimetre is always the same number of metres.

But it keeps something. Every point, its picture and the lens lie on one straight line, and the film is flat. So straight lines have straight pictures. We shall find out that this leaves the picture very little freedom.

## The eye is zero again

Put the zero of a vector space into the lens of the camera. The road and its picture are then [two lines in one plane that contains zero][^two]. Neither of them goes through zero itself. A point of the road and its picture lie on one line through zero. So for each point $P$ of the road that comes into the picture there is a point $Q$ of the picture and a number $\lambda$ with

$$P = \lambda\, Q .$$

[^two]: ![two]
  Lens, picture and road, seen from the side. We draw the picture in front of the lens. In a camera it is behind it and upside down, on the same lines.

If you have read [what a point at infinity is](/read/dev.geo.infinity.height.two-rails), you know this step: $P$ and $Q$ are the same point of a projective space, given by two vectors.

Now measure. The road consists of the points $P_0 + s v$, where $P_0$ is the first post, $v$ leads from each post to the next, and $s$ counts the posts from $s = 0$. The picture consists of the points $Q_0 + x w$, where $Q_0$ is the picture of the first post, $w$ is one millimetre along the picture, and $x$ counts the millimetres. The plane has the dimension $2$, and the picture does not go through zero. So $Q_0$ and $w$ are a basis. So there are numbers with

$$P_0 = \alpha\, Q_0 , \qquad v = \gamma\, Q_0 + \delta\, w .$$

Hence $P_0 + sv = (\alpha + \gamma s)\, Q_0 + \delta s\, w$. Divide by the first coefficient, and you have the picture point:

$$x = \frac{\delta s}{\alpha + \gamma s} .$$

*This is all that a photograph can do to a road.* There are three unknown numbers, but only their ratios matter. So two more posts decide everything. From $x = 15$ for $s = 1$ and $x = 24$ for $s = 2$ we get

$$15\,(\alpha + \gamma) = \delta , \qquad 24\,(\alpha + 2\gamma) = 2\delta .$$

This gives $\alpha = 3\gamma$ and $\delta = 60\gamma$, and so

$$x = \frac{60\,s}{3 + s} .$$

Only posts with $3 + s > 0$ are in front of the camera. If the road goes back far enough, the post with $s = -3$ is neither in front of the lens nor behind it, and has no picture. Those with $3 + s < 0$ are behind it.

:::pause
Where is the car? And where does the road end in the picture, if it goes on for ever?
+++
From $40\,(3 + s) = 60\,s$ we get $s = 6$. The car stands at the sixth post after the first, $300$ metres away from the first one.

If $s$ grows, then $\frac{60 s}{3 + s} = \frac{60}{1 + 3/s}$ comes as near as we like to $60$. The road ends at $60$ millimetres. This is the picture of its point at infinity.
:::

Nobody had to tell us where the camera was.

## The maps behind it

For a whole plane it is the same. A point of the plane and its picture lie on one line through the lens, and the coordinates change by a linear map of a space with three dimensions.

:::atom geo.infinity.map | Projective maps
Let $W$ and $W'$ be vector spaces over a field $K$, and let $A \colon W \to W'$ be a linear bijection. It sends lines through $0$ to lines through $0$, and so it gives a bijection $\mathbb P(W) \to \mathbb P(W')$ of the projective spaces. Such a map is called a *projective map*. It sends lines to lines, and flats to flats of the same dimension. The maps $A$ and $\lambda A$ with $\lambda \neq 0$ give the same map.
:::

In coordinates with the height first, the point $(x, y)$ of a plane is the vector $(1, x, y)$. The matrix sends it to a vector $(h', x', y')$, and one divides by $h'$. So the formulas are [fractions with one common denominator][^formula]. Where the denominator is $0$, the point goes to infinity. And a point at infinity, with $h = 0$, may come to a place that one can see.

[^formula]: For our road the matrix is $\begin{pmatrix} 3 & 1 \\ 0 & 60 \end{pmatrix}$. It sends $(1, s)$ to $(3 + s,\ 60 s)$. It sends the point at infinity $(0, 1)$ to $(1, 60)$.

:::atom geo.infinity.projection | Taking a picture
Let two hyperplanes of a projective space be given, and a point $z$ that lies on neither of them. Send each point $p$ of the first to the point $p'$ in which the line through $z$ and $p$ meets the second. This is a projective map. It is called the *central projection* from $z$.
:::

*Why it is linear.* Let $e$ be a vector for $z$. The second hyperplane is given by an equation $\varphi = 0$, with a linear map $\varphi \colon W \to K$, and $\varphi(e) \neq 0$. If $u$ is a vector for $p$, then $p'$ has a vector $u + \lambda e$. From $\varphi(u + \lambda e) = 0$ we get $\lambda = -\varphi(u)/\varphi(e)$, which is linear in $u$. The projection in the other direction is the inverse.

::drills formula

::live geo-infinity/road

## When are ratios kept?

Some photographs do keep ratios. In our formula $x$ is a multiple of $s$ exactly when $\gamma = 0$, that is, when $v$ is a multiple of $w$. Then the road is parallel to its picture, and the point at infinity of the road stays at infinity. This is the general rule.

:::atom geo.infinity.affine-maps | Who keeps infinity
Let $X$ and $Y$ be affine spaces over a field, together with their points at infinity. Every bijective affine map $X \to Y$ extends in exactly one way to a projective map. A projective map comes from an affine one in this way exactly when it sends the points at infinity of $X$ to the points at infinity of $Y$.
:::

One sees it from the height. The vectors of height $0$ are the points at infinity. If a linear bijection sends them to vectors of height $0$, then it multiplies all heights by one number. Divide by this number, and points of height $1$ go to points of height $1$. Such a map is affine.

So the bijective [affine maps](/read/dev.geo.affine.determined.three-points), which keep midpoints and all ratios on a line, are the projective maps that send infinity to infinity.

::drills ratios

If you photograph a painting straight from the front, you get such a map, namely a homothety. The shadow of a flat kite on flat ground, in the light of the sun, is another example, if the kite is not edge-on to the sun. The sun is so far away that its rays are as good as parallel. So parallel lines have parallel shadows, and [the ratios on a line are kept](/read/dev.geo.affine.thales.without-a-ruler).

## A ratio of ratios

A ratio on the road needs *three* points: "the car is $6$ times as far from the first post as the second post is". Why does the picture not keep it? Because one more point is hidden in it. The place $s$ is measured by the first post, the second post, *and the point at infinity*, which is where the counting never arrives. In the picture this point has moved to $60$, and one can see it.

So take all four seriously. A line in a projective space is $\mathbb P(L)$ with $\dim L = 2$. Three points of it are enough for a scale.

:::atom geo.infinity.cross-ratio | The cross ratio
Let $A, B, C$ be three different points of a projective line $\mathbb P(L)$ over $K$. There are vectors $a, b$ in $L$ such that $A = Ka$, $B = Kb$ and $C = K(a + b)$, and they are unique up to a common factor. Every point $D \neq A$ of the line is $K(ta + b)$ for exactly one number $t$. This number is the *cross ratio* of the four points:

$$\operatorname{cr}(A, B, C, D) = t .$$
:::

So the cross ratio is the place of $D$ on a scale on which $A$ is at infinity, $B$ is at $0$ and $C$ is at $1$. On our road this is just the number of the post.

A linear bijection sends $ta + b$ to $t$ times the image of $a$ plus the image of $b$. So it cannot change $t$. This proves the first sentence of the most important fact about photographs.

:::atom geo.infinity.cross-ratio-kept | What every picture keeps
Projective maps, and so also central projections, keep the cross ratio of four points $A, B, C, D$ on a line, with $A, B, C$ different and $D \neq A$. If $A, B, C, D$ are points of an affine line with $A, B, C$ different and $D \neq A$, then

$$\operatorname{cr}(A, B, C, D) = \frac{D - B}{C - B} \cdot \frac{C - A}{D - A} .$$

If $A$ is the point at infinity of the line, then $\operatorname{cr}(A, B, C, D) = \dfrac{D - B}{C - B}$.
:::

The formula follows from the first sentence. Let $D$ run along the line. The right side is $k\,\frac{D - B}{D - A}$ with a number $k \neq 0$. The matrix of this fraction is invertible, because $A \neq B$. So it is a projective map. It sends $A$ to infinity, $B$ to $0$ and $C$ to $1$. Hence the cross ratio is the same as that of $\infty, 0, 1$ and the value of the fraction, and this is the value itself.

The first factor is the ratio that one would like to have. The second one corrects it, because $A$ is not at infinity. Try it on the picture. The point at infinity is at $60$, the first posts are at $0$ and $15$, and the car is at $40$:

$$\frac{40 - 0}{15 - 0} \cdot \frac{15 - 60}{40 - 60} = \frac{40}{15} \cdot \frac{45}{20} = 6 .$$

This is the sixth post, as before. *On a line in a photograph you may measure with any unit and from any place, if you measure four points.*

::drills cross

::live geo-infinity/road show=ruler

## With a ruler and nothing else

You have the photograph of a long street, and a ruler without any marks. The street has two straight parallel borders. At each of two places two lamps stand on the borders, exactly opposite to each other. Can you find the place in the middle between the two pairs, as it is on the street, and not as it is in the picture?

:::pause
On the street the four lamps are the corners of a rectangle. How do you find its middle, without measuring?
+++
The diagonals of a rectangle cross in its middle. The picture of a diagonal is the line through the pictures of the corners. So draw the two diagonals in the picture. Their common point is the picture of the middle.
:::

Midpoints have a cross ratio. If $A$ is at infinity, then $\operatorname{cr}(A, B, C, D) = -1$ means $D - B = -(C - B)$. So $B$ is the midpoint of $C$ and $D$, if $1 + 1 \neq 0$. The following says it [without infinity][^harmonic]. The letters now have a new meaning: $A, B, C, D$ are the corners of a quadrilateral, and no longer points of one line.

[^harmonic]: ![harmonic]
  The four corners $A, B, C, D$ and the four points $P, Q, R, S$ on one line. The two diagonals are dashed. Draw another quadrilateral, and the cross ratio is again $-1$.

:::atom geo.infinity.harmonic | The quadrilateral
Let $A, B, C, D$ be four points of a projective plane over a field, no three of them on one line. Let $P$ be the common point of $AB$ and $CD$, and $Q$ that of $AD$ and $BC$. Let the line $PQ$ meet $AC$ in $R$ and $BD$ in $S$. Then

$$\operatorname{cr}(P, Q, R, S) = -1 .$$
:::

So from three different points $P, Q, R$ of a line one finds the fourth with a ruler alone. Take $A$ outside the line, and $C$ on the line $AR$, different from $A$ and $R$. Then $PA$ and $QC$ meet in $B$, and $PC$ and $QA$ meet in $D$. The line $BD$ leads to $S$. Whatever quadrilateral one draws, one always ends in the same point.

:::pause
You have a segment with the ends $R$ and $S$, a line parallel to it, and a ruler without marks. Can you find the midpoint of the segment?
+++
Yes. Choose a point $X$ outside of the two lines, and not halfway between them. Let $XR$ and $XS$ meet the parallel in $R'$ and $S'$. Let $RS'$ and $SR'$ meet in $Y$. The line $XY$ goes through the midpoint. Look at the triangle $XRS$. The parallel divides the sides $XR$ and $XS$ in the same ratio. If one goes round the triangle, one of these two ratios is turned over, and so their product is $1$. The lines $RS'$, $SR'$ and $XY$ meet in $Y$. By [the theorem on three lines from the corners](/read/dev.geo.affine.ceva.masses-and-water) the third ratio is $1$, too, and $XY$ meets $RS$ in its midpoint.
:::

:::recall guess
This was your guess about the car. Was anything missing?
:::

:::write whole-proof proof | The number of the quadrilateral
Prove that $\operatorname{cr}(P, Q, R, S) = -1$ in the figure above. Let $W$ be the vector space of dimension $3$ that belongs to the plane.
+++ hint
Choose vectors $a, b, c, d$ for the four corners with $a + b + c + d = 0$. Why is this possible?
+++ hint
$P$ lies on the line $AB$ and on the line $CD$. Which vector is a sum of multiples of $a, b$ and also of $c, d$?
+++
*The vectors.* Take any vectors for the four corners. As $\dim W = 3$, there is a relation between them in which not all coefficients are $0$. No coefficient is $0$, for otherwise three of the points would be on one line. Replace the vectors by the multiples that occur in the relation. Now $a + b + c + d = 0$, and any three of the vectors are linearly independent.

*The points.* The vector $p = a + b = -(c + d)$ gives a point on $AB$ and on $CD$, so it gives $P$. In the same way $q = b + c = -(a + d)$ gives $Q$. These two are linearly independent, and $p = a + b$ is neither a combination of $a$ and $c$ nor one of $b$ and $d$. So $PQ$ is not one of the lines $AC$ and $BD$. The vector $p - q = a - c$ gives a point on $PQ$ and on $AC$, so it gives $R$. And $p + q = b - d$, since $a + b + c = -d$. This gives a point on $PQ$ and on $BD$, so it gives $S$.

*The cross ratio.* For $P$ and $Q$ take the vectors $p$ and $-q$. Their sum $p - q$ gives $R$, as the definition wants it. The point $S$ is given by $p + q$, and so also by $-(p + q) = (-1)\,p + (-q)$. So the number is $-1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a map destroys a ratio, look for the point that it has moved. Often it is the point at infinity.
- Three points make a scale. The fourth one has a number.
- What is said only with sums of vectors and factors is kept by every linear bijection.
- Measure what is kept, and you need not know how the picture was made.
:::

## Problems

::problem x.geo.infinity.conics

:::write lenses proof | A lens is a projective map
A thin lens has a focal length $f \neq 0$, which is negative for a lens that spreads the light. From a point at the distance $a$ in front of it, it makes an image at the distance $b$ behind it. Both are measured along the axis of the lens, and

$$\frac1a + \frac1b = \frac1f .$$

A negative $b$ means that the image lies in front of the lens, and a negative $a$ that the light runs towards a point behind the lens.

1. Write $b$ as a fraction in $a$, and find a matrix for the map $a \mapsto b$. Where does the point at infinity go, and which point goes to infinity? Say it in the words of a photographer.
2. Two thin lenses with the focal lengths $f$ and $g$ stand directly one behind the other. The image of the first is the object of the second. What is the distance $a'$ of this object for the second lens, if the first makes its image at the distance $b$? Let $f + g \neq 0$. Show with matrices that the two together act like one lens, and find its focal length. What happens if $f + g = 0$?
3. Write the lens with $u = \frac1a$ and $w = \frac1b$. Why is everything so much easier now? Which point has been put at infinity?
+++ hint
The point $a$ is the vector $(1, a)$, with the height first. The matrix is determined up to a factor.
+++ hint
In the second part $a' = -b$.
+++
1. From $\frac1b = \frac1f - \frac1a = \frac{a - f}{af}$ we get $b = \dfrac{fa}{a - f}$. So $(1, a)$ goes to a multiple of $(a - f,\ fa)$, and the matrix is
$$M_f = \begin{pmatrix} -f & 1 \\ 0 & f \end{pmatrix} .$$
The point at infinity is $(0, 1)$ and goes to $(1, f)$, that is, to $b = f$. The point $a = f$ goes to infinity. If $f > 0$, what is very far away is sharp at the distance $f$ behind the lens, and light from the focus, $a = f$, leaves the lens as parallel rays. If $f < 0$, the image of what is far away lies in front of the lens, and light that runs towards the point at the distance $|f|$ behind the lens leaves it as parallel rays.

2. The image lies behind the first lens at the distance $b$, and so behind the second one, too. So $a' = -b$. The change of sign has the matrix $N$ with the diagonal $1, -1$. We get
$$\begin{aligned} M_g N M_f &= \begin{pmatrix} -g & 1 \\ 0 & g \end{pmatrix} \begin{pmatrix} -f & 1 \\ 0 & -f \end{pmatrix} \\ &= \begin{pmatrix} fg & -(f + g) \\ 0 & -fg \end{pmatrix} . \end{aligned}$$
If $f + g \neq 0$, divide by $-(f + g)$. This is the matrix $M_k$ with $k = \dfrac{fg}{f + g}$, and so $\frac1k = \frac1f + \frac1g$. If $f + g = 0$, the matrix gives $a \mapsto -a$. The image is where the point is, as with a window pane.

3. Now $w = \frac1f - u$. The map is affine, because the point that it sends to infinity is infinity itself: $u = \infty$ is $a = 0$, the place of the lens, and the lens keeps this place. In the first part infinity was moved, and one needed fractions. For two lenses one gets $\frac1g - (-(\frac1f - u)) = \frac1f + \frac1g - u$ at once.
:::
