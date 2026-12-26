---
title: To the horizon
question: What does a picture keep?
subject: Geometry
treatise: projective-t
needs: >-
  You need to know [what a point at infinity is](R:dev.geo.infinity.height.two-rails) and that three vectors that do not lie in one plane through zero form a basis of space. The first is explained again in a few words.
---

A floor of square tiles, and a picture of it. *Take hold of the four golden corners and pull.* You decide about one tile. The picture decides about all the others.

[[above|From above]] [[street|From the street]] [[corner|Across a corner]]

You can pull as you like, as long as the four corners stay a convex quadrilateral. Then there is exactly one floor that fits. Lines that are parallel on the floor run to one point in the picture, and the points of all directions lie on one line, the horizon. The diagonals run to two points of it. (Seen straight from above, all these points are infinitely far away.)

A picture like this one need not keep lengths or angles, nor the middle of a segment, nor that two lines are parallel. What is left? *Straight lines remain straight, and a point on a line remains on it.* It sounds like very little. **But this little has a geometry of its own**, with theorems about lines that need no ruler with marks, and with one curve where the usual geometry has three.

## Through the eye
@ Where do parallel lines meet?

Put your eye in the place of zero. From each point of the floor a ray goes to the eye, and where it passes the glass, there is the picture of the point. Turn the drawing by *dragging it*.

[[#rays]]So a point of the picture is really *a line through the eye*, and we write it by the coordinates of any vector on it, except zero: $[x:y:z]$ and $[2x:2y:2z]$ are the same point. A straight line in the picture is *a plane through the eye*. All lines through zero in space together are the **projective plane**.

Now nothing is missing any more. Two different planes through zero always have a line in common. So

*two different lines of the projective plane meet in exactly one point.*

If two lines on the floor are parallel, the two planes from the eye through them meet in a line that is parallel to both, and so it never reaches the floor. In the picture this line is a point like any other. It is the dashed ray here. All horizontal rays together form one plane, and it cuts the glass in the horizon.

[[#frame]]Why do four corners decide everything? A picture of a picture is given by an invertible matrix, which takes lines through zero to lines through zero. Multiples of a matrix do the same, if the factor is not zero.

*Let four points be given, no three on one line, and four others of the same kind. Then exactly one matrix, up to a factor, takes the first to the first, the second to the second, and so on.* {frame}

*Proof.* Choose vectors $v_1,v_2,v_3,v_4$ on the four lines through zero. The first three form a basis, so $v_4=c_1v_1+c_2v_2+c_3v_3$. No $c_i$ is zero, for otherwise three of the points would lie on one line. So we may take $c_iv_i$ in the place of $v_i$, and then
$$v_4=v_1+v_2+v_3 .$$
Do the same with the others: $w_4=w_1+w_2+w_3$. The matrix with $v_i\mapsto w_i$ for $i=1,2,3$ takes $v_4$ to $w_4$ too. And if a matrix takes each $v_i$ to a multiple $m_iw_i$, then $m_4(w_1+w_2+w_3)=m_1w_1+m_2w_2+m_3w_3$, so all $m_i$ are equal.

This is how one finds from a photograph [where a boat stands in a painting](R:dev.geo.infinity.frames.boat-in-the-painting).

## Four lamps
@ How far away is the fourth?

Three lamps at the edge of a street stand at equal distances. *Drag the fourth.*

[[view|Another view]] [[third|Put it in its place]] [[away|Send it far away]]

In the picture the lamps $A$, $B$, $C$ need not be at equal distances. They are only if the street is parallel to the glass. (In the picture, the point $t$ of the street has a coordinate $\frac{at+b}{ct+d}$. From $t=0$ to $1$ it grows by $\frac{ad-bc}{d(c+d)}$, and from $1$ to $2$ by $\frac{ad-bc}{(c+d)(2c+d)}$. These are equal only if $c=0$. Then no point of the street has its picture at infinity, and that is so only if it is parallel to the glass.) Lengths are lost, and so are their ratios. But this ratio of ratios is kept:
$$R=\frac{AC\cdot BD}{BC\cdot AD}.$$

[[#cross]]*Proof.* Let $E$ be the eye and $h$ its distance from the line on which the four points lie. The triangle $AEC$ has the area $\frac12h\cdot AC$, and also $\frac12\,EA\cdot EC\cdot\sin(AEC)$. So
$$AC=\frac{EA\cdot EC}{h}\,\sin(AEC),$$
and likewise for the other three. In $R$ all factors $EA$, $EB$, $EC$, $ED$ and $h$ cancel, and there remains
$$R=\frac{\sin(AEC)\,\sin(BED)}{\sin(BEC)\,\sin(AED)}.$$
This depends only on the four rays. If all four points have a picture, it does not matter where on their rays they are. The points on the street and the points on the glass lie on the same rays, so $R$ is the same for both. {cross}

On the street, let the lamps stand at $0$, $1$, $2$ and, beyond the third, at $x$. Then $R=\frac{2(x-1)}{x}$. If the fourth is in its place, $x=3$, this is $\frac43$. So in *every* picture of four lamps at equal distances one measures $\frac43$, from wherever it was taken. And if one measures $R$ in a photograph, one knows $x=\frac2{2-R}$, though nobody knows where the camera was. The farther away the fourth lamp is, the nearer is $R$ to $2$, and $2$ belongs to the horizon itself. [A car on a road](R:dev.geo.infinity.cross-ratio.the-car) can be found like this.

## Two triangles
@ Can one prove something about flat figures by leaving the plane?

Three ropes hang from one point. On each a knot is tied above, and each ends on the floor. *Turn the tent by dragging it, or slide a knot along its rope.*

[[lines|Only the lines]] [[space|As a tent]]

[[#desargues]]The knots form a triangle $ABC$, and the ends form another, $A'B'C'$. Extend the side $AB$ and the side $A'B'$ until they meet. Do the same with the other two pairs. *The three points lie on one line.*

In space one sees at once why. The two ropes through $A$ and $B$ lie in one plane, and in it lie $AB$ and $A'B'$ too. So these lines meet, infinitely far away if the two knots hang at the same height. The point lies in the plane of the triangle above and also in the floor. *Two planes have only one line in common, and all three points lie on it.*

Now look at the screen. There is no space there. There are ten points and ten lines in a plane, and the theorem holds for them. Is every flat figure of this kind the picture of a tent? This proves it:

Let the two triangles lie in one plane, and let $A,A'$ and $B,B'$ and $C,C'$ lie on three different lines through $O$. The points $O$, $A$, $A'$ are to be three different ones, and likewise with $B$ and $C$, and sides that correspond are to be different lines. We work in space with its points at infinity, where two lines in one plane always meet.

Take a point $S$ outside the plane, and on the line $OS$ a point $S'$ that is neither $O$ nor $S$. The lines $AS$ and $A'S'$ lie in the plane through $OA$ and $OS$, so they meet, in a point $A''$. It is not in the old plane, for $AS$ meets that plane only in $A$, and $A'S'$ only in $A'$. In the same way one gets $B''$ and $C''$. Seen from $S$, these three points cover $A$, $B$ and $C$, so they do not lie on one line. They span a new plane, and it cuts the old one in a line $m$.

Now $AB$ and $A''B''$ lie in a plane through $S$. So they meet, and they can do so only on $m$. The same is true of $A'B'$ and $A''B''$, with $S'$. But $A''B''$ meets $m$ in only one point. So $AB$ and $A'B'$ meet there. {desargues}

This is the theorem of Girard Desargues, who was an engineer and architect, from the seventeenth century. The third dimension is not only a convenience. There are planes made of points and lines in which the theorem is false, for instance [one with a sheet of glass in it](R:dev.geo.projective.moulton.half-of-glass). Such a plane is no plane of a space in which points, lines and planes meet as they do here.

## One curve
@ What does a circle look like if one stands in it?

A circle is painted on the floor. *Drag up and down to walk*, towards it and into it.

[[ellipse|Before it]] [[parabola|On its edge]] [[hyperbola|Inside]]

[[#conic]]Look straight ahead, along a line over the middle of the circle, through an upright glass that stands square to this line. From outside one sees an ellipse. If one stands on the edge, the curve opens, and one sees a parabola. Its arms run away from the horizon, downwards and to both sides. If one stands in the circle, one sees a hyperbola. Its second branch, the dashed one, is what lies behind you: the rays from there go through the eye and reach the glass above the horizon.

*Why?* Let the circle be $x^2+y^2=1$, and let the eye be above the point $(0,-d)$. It looks in the direction of the $y$-axis, and the glass is square to that. In suitable units, with $V$ measured downwards from the height of the eye, the point $(x,y)$ of the floor has the picture
$$U=\frac x{y+d},\qquad V=\frac1{y+d},$$
and $V=0$ is the horizon. So $x=\frac UV$ and $y=\frac1V-d$. Put this into the equation of the circle and multiply by $V^2$:
$$U^2+(1-dV)^2=V^2 .$$
On the edge, $d=1$, and this is the parabola $V=\frac{1+U^2}2$. Otherwise one can complete the square:
$$U^2+(d^2-1)\left(V-\tfrac d{d^2-1}\right)^2=\frac1{d^2-1}.$$
For $d>1$ this is an ellipse. For $d<1$ the two squares have different signs, and it is a hyperbola.

One can see the three cases without calculating. The points on the floor that have no picture lie on one line, $y=-d$. It is the line under the eye, parallel to the glass, for from there the ray to the eye does not meet the glass. The picture reaches infinity as often as the circle meets that line: not at all, in one point where it touches, or in two.

So in the projective plane there is only *one* curve here, with its points at infinity. **Which of the three one sees does not depend on the curve, but on which line one has chosen to be infinitely far away.** Whatever is true of a circle, and speaks only of points, lines and where they meet, is true of all three.

## Six points
@ Does it pay to have one curve instead of three?

Take six different points of the circle, in any order, and join each with the next and the last with the first. *Drag the points.*

[[stand|Stand elsewhere]] [[mix|Other points]]

[[#pascal]]*The first side meets the fourth, the second the fifth, and the third the sixth. These three points lie on one line.* {pascal} Blaise Pascal found this when he was sixteen.

*Proof.* Let $l_1=0,\dots,l_6=0$ be the equations of the sides. We compare the products
$$l_1l_3l_5\qquad\text{and}\qquad l_2l_4l_6 .$$
At each of the six points both are zero, for one side with an odd number and one with an even number go through it. Choose a seventh point of the circle. No side goes through it, for a line meets the circle in at most two points. So there is a number $\lambda$, not zero, such that
$$F=l_1l_3l_5-\lambda\,l_2l_4l_6$$
is zero there too. Now the points of the circle can be written as
$$\left[\,1-t^2:2t:1+t^2\,\right],$$
and all but $[-1:0:1]$ are reached by some $t$. (We turn the circle so that this one is none of the seven.) If we put this into $F$, we get a polynomial in $t$ of degree at most $6$, with seven zeros. So all its coefficients are zero. The coefficient of $t^6$ is the value of $F$ at $(-1,0,1)$, so the missing point is not missing: *$F$ is zero on the whole circle.*

Then $F$ is divisible by the equation of the circle $K$. For with $K=x^2+y^2-z^2$ one can replace $y^2$ in $F$ by $z^2-x^2$ until a remainder $a+by$ is left, with $a$ and $b$ in $x$ and $z$ alone. Let $z>0$ and let $x$ lie between $-z$ and $z$. Then there are two points $(x,y,z)$ and $(x,-y,z)$ of the circle, with $y\ne0$, and $a+by$ and $a-by$ are both zero. So $a$ and $b$ are zero for all these $x$ and $z$, and hence everywhere. So
$$l_1l_3l_5-\lambda\,l_2l_4l_6=K\cdot m,$$
The left side is not zero everywhere, for on the first side, away from the other lines, only the second product is left. It has the degree $3$, so $m$ has the degree $1$, and $m=0$ is a line. Where the first side meets the fourth, $l_1=l_4=0$, and the left side is zero. The point is not on the circle, for the first side meets the circle only in the points $1$ and $2$, and the fourth only in $4$ and $5$. So $m$ is zero there. The same holds for the other two pairs.

We have proved it for a circle. But the theorem speaks only of points and lines, and an invertible matrix keeps these. We have seen one ellipse, one parabola and one hyperbola as pictures of the circle. Every other one comes from these by moving, turning and stretching in two directions, and matrices do this too. So the theorem holds for each ellipse, each parabola and each hyperbola, as you see if you stand elsewhere. Even if all six points can be seen, the points where the sides meet may lie at infinity.

## Points for lines
@ What if the two words are exchanged?

A line of the projective plane has an equation $ax+by+cz=0$. It is given by three numbers, up to a common factor, just like a point. And the point $[x:y:z]$ lies on the line $[a:b:c]$ if
$$ax+by+cz=0 .$$
This does not change if the two triples change places.

[[#dual]]*Drag the three points.* To each belongs the line of its colour, the one with the same numbers (here with a sign, so that $[a:b:-1]$ is the line $ax+by=1$). *When the points lie on one line, the three lines go through one point.* {dual}

[[collinear|Put them on one line]]

**So each theorem of this plane about points and lines, and which lies on which, has a second one, in which the two words are exchanged.** One need not prove it again, for the same numbers satisfy the same equations. That two different points have exactly one line in common becomes: two different lines have exactly one point in common. And Desargues' theorem turns into its own converse. If corresponding sides of two triangles meet in three different points of one line, the lines through corresponding corners go through one point. The conditions are exchanged too: corresponding corners are different, and so are corresponding sides, and no side is the line on which they meet.

One can [draw to a point that is off the paper](R:dev.geo.infinity.duality.off-the-paper) like this, by solving the other problem.

At the beginning, the floor seemed to lose nearly everything on its way into the picture. But a circle, an ellipse, a parabola and a hyperbola had been four things because one line was treated differently from all others. In the picture it is a line like any other.

::inquiries
