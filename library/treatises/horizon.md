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

You can pull as you like, as long as the four corners stay a convex quadrilateral. Then there is exactly one floor that fits. Its parallel lines run together, and where they do, there is the horizon. The diagonals run to a point of the same line.

A picture like this one keeps no length and no angle. It does not keep the middle of a segment, nor that two lines are parallel. What is left? *Straight lines remain straight, and a point on a line remains on it.* It sounds like very little. **But this little has a geometry of its own**, with theorems about lines that need no ruler with marks, and with one curve where the usual geometry has three.

## Through the eye
@ Where do parallel lines meet?

Put your eye in the place of zero. From each point of the floor a ray goes to the eye, and where it passes the glass, there is the picture of the point. Turn the drawing by *dragging it*.

[[#rays]]So a point of the picture is really *a line through the eye*, and we write it by the coordinates of any vector on it: $[x:y:z]$ and $[2x:2y:2z]$ are the same point. A straight line in the picture is *a plane through the eye*. All lines through zero in space together are the **projective plane**.

Now nothing is missing any more. Two different planes through zero always have a line in common. So

*two different lines of the projective plane meet in exactly one point.*

If two lines on the floor are parallel, the two planes from the eye through them meet in a line that is parallel to both, and so it never reaches the floor. In the picture this line is a point like any other. It is the dashed ray here. All horizontal rays together form one plane, and it cuts the glass in the horizon.

[[#frame]]Why do four corners decide everything? A picture of a picture is given by an invertible matrix, which takes lines through zero to lines through zero. Multiples of a matrix do the same.

*Let four points be given, no three on one line, and four others of the same kind. Then exactly one matrix, up to a factor, takes the first to the second.*

*Proof.* Choose vectors $v_1,v_2,v_3,v_4$ on the four lines through zero. The first three form a basis, so $v_4=c_1v_1+c_2v_2+c_3v_3$. No $c_i$ is zero, for otherwise three of the points would lie on one line. So we may take $c_iv_i$ in the place of $v_i$, and then
$$v_4=v_1+v_2+v_3 .$$
Do the same with the others: $w_4=w_1+w_2+w_3$. The matrix with $v_i\mapsto w_i$ for $i=1,2,3$ takes $v_4$ to $w_4$ too. And if a matrix takes each $v_i$ to a multiple $m_iw_i$, then $m_4(w_1+w_2+w_3)=m_1w_1+m_2w_2+m_3w_3$, so all $m_i$ are equal.

This is how one finds from a photograph [where a boat stands in a painting](R:dev.geo.infinity.frames.boat-in-the-painting).

## Four lamps
@ How far away is the fourth?

Three lamps at the edge of a street stand at equal distances. *Drag the fourth.*

[[view|Another view]] [[third|Put it in its place]] [[away|Send it far away]]

In the picture the lamps $A$, $B$, $C$ are not at equal distances. Lengths are lost, and so are their ratios. But this ratio of ratios is kept:
$$R=\frac{AC\cdot BD}{BC\cdot AD}.$$

[[#cross]]*Proof.* Let $E$ be the eye and $h$ its distance from the line on which the four points lie. The triangle $AEC$ has the area $\frac12h\cdot AC$, and also $\frac12\,EA\cdot EC\cdot\sin(AEC)$. So
$$AC=\frac{EA\cdot EC}{h}\,\sin(AEC),$$
and likewise for the other three. In $R$ all factors $EA$, $EB$, $EC$, $ED$ and $h$ cancel, and there remains
$$R=\frac{\sin(AEC)\,\sin(BED)}{\sin(BEC)\,\sin(AED)}.$$
This depends only on the four rays. The points on the street and the points on the glass lie on the same rays, so $R$ is the same for both.

On the street, let the lamps stand at $0$, $1$, $2$ and $x$. Then $R=\frac{2(x-1)}{x}$. If the fourth is in its place, $x=3$, this is $\frac43$. So in *every* picture of four lamps at equal distances one measures $\frac43$, from wherever it was taken. And if one measures $R$ in a photograph, one knows $x=\frac2{2-R}$, though nobody knows where the camera was. On the horizon $R=2$. [A car on a road](R:dev.geo.infinity.cross-ratio.the-car) can be found like this.

## Two triangles
@ Can one prove something about flat figures by leaving the plane?

Three ropes hang from one point. On each a knot is tied above, and each ends on the floor. *Turn the tent by dragging it, or slide a knot along its rope.*

[[lines|Only the lines]] [[space|As a tent]]

[[#desargues]]The knots form a triangle $ABC$, and the ends form another, $A'B'C'$. Extend the side $AB$ and the side $A'B'$ until they meet. Do the same with the other two pairs. *The three points lie on one line.*

In space one sees at once why. The two ropes through $A$ and $B$ lie in one plane, and in it lie $AB$ and $A'B'$ too. So these lines meet. The point lies in the plane of the triangle above and also in the floor. *Two planes have only one line in common, and all three points lie on it.*

Now look at the screen. There is no space there. There are ten points and ten lines in a plane, and the theorem holds for them. Is every flat figure of this kind the picture of a tent? This proves it:

Let the two triangles lie in one plane, and let $A,A'$ and $B,B'$ and $C,C'$ lie on three different lines through $O$, with all the sides different. Take a point $S$ outside the plane, and another point $S'$ on the line $OS$. The lines $AS$ and $A'S'$ lie in the plane through $OA$ and $OS$, so they meet, in a point $A''$. In the same way one gets $B''$ and $C''$. These three points lie in a new plane, and it cuts the old one in a line $m$. Now $AB$ and $A''B''$ lie in a plane through $S$. So they meet, and they can do so only on $m$. The same is true of $A'B'$ and $A''B''$, with $S'$. But $A''B''$ meets $m$ in only one point. So $AB$ and $A'B'$ meet there.

This is the theorem of Girard Desargues, who was an engineer and architect, from the seventeenth century. The third dimension is not only a convenience. There are planes made of points and lines in which the theorem is false, for instance [one with a sheet of glass in it](R:dev.geo.projective.moulton.half-of-glass). Such a plane lies in no space.

## One curve
@ What does a circle look like if one stands in it?

A circle is painted on the floor. *Drag up and down to walk*, towards it and into it.

[[ellipse|Before it]] [[parabola|On its edge]] [[hyperbola|Inside]]

[[#conic]]From outside one sees an ellipse. If one stands on the edge, the curve opens and runs up to the horizon, and one sees a parabola. If one stands in the circle, one sees a hyperbola. Its second branch, the dashed one, is what lies behind you: the rays from there go through the eye and reach the glass above the horizon.

*Why?* The points on the floor that have no picture lie on one line. It is the line under the eye, parallel to the glass, for from there the ray to the eye does not meet the glass. A picture of the circle is a curve of degree $2$, because putting new coordinates into the equation of the circle does not raise the degree. And it reaches infinity as often as the circle meets that line: not at all, in one point where it touches, or in two. These are the ellipse, the parabola and the hyperbola.

So in the projective plane there is only *one* curve here. **Which of the three one sees does not depend on the curve, but on which line one has chosen to be infinitely far away.** Whatever is true of a circle, and speaks only of points, lines and where they meet, is true of all three.

## Six points
@ Does it pay to have one curve instead of three?

Take six points of the circle, in any order, and join each with the next and the last with the first. *Drag the points.*

[[stand|Stand elsewhere]] [[mix|Other points]]

[[#pascal]]*The first side meets the fourth, the second the fifth, and the third the sixth. These three points lie on one line.* Blaise Pascal found this when he was sixteen.

*Proof.* Let $l_1=0,\dots,l_6=0$ be the equations of the sides. We compare the products
$$l_1l_3l_5\qquad\text{and}\qquad l_2l_4l_6 .$$
At each of the six points both are zero, for one side with an odd number and one with an even number go through it. Choose a seventh point of the circle and a number $\lambda$ such that
$$F=l_1l_3l_5-\lambda\,l_2l_4l_6$$
is zero there too. Now the points of the circle can be written as
$$\left[\,1-t^2:2t:1+t^2\,\right],$$
and all but one are reached by some $t$. (We turn the circle so that it is none of the seven.) If we put this into $F$, we get a polynomial in $t$ of degree at most $6$, with seven zeros. So it is zero everywhere: *$F$ is zero on the whole circle.*

Then $F$ is divisible by the equation of the circle $K$. For with $K=x^2+y^2-z^2$ one can replace $y^2$ in $F$ by $z^2-x^2$ until a remainder $a+by$ is left, with $a$ and $b$ in $x$ and $z$ alone. It is zero at $(x,y,z)$ and at $(x,-y,z)$ on the circle, so $a$ and $b$ are zero for all $x$ between $-z$ and $z$, and hence everywhere. So
$$l_1l_3l_5-\lambda\,l_2l_4l_6=K\cdot m,$$
and as the left side has the degree $3$, $m$ has the degree $1$. So $m=0$ is a line. Where the first side meets the fourth, $l_1=l_4=0$, and the left side is zero. The point is not on the circle, for the first side meets the circle only in the points $1$ and $2$, and the fourth only in $4$ and $5$. So $m$ is zero there. The same holds for the other two pairs.

We have proved it for a circle. But the theorem speaks only of points and lines. So it holds for each ellipse, each parabola and each hyperbola, as you see if you stand elsewhere.

## Points for lines
@ What if the two words are exchanged?

A line of the projective plane has an equation $ax+by+cz=0$. It is given by three numbers, up to a common factor, just like a point. And the point $[x:y:z]$ lies on the line $[a:b:c]$ if
$$ax+by+cz=0 .$$
This does not change if the two triples change places.

[[#dual]]*Drag the three points.* To each belongs the line of its colour, the one with the same numbers (here with a sign, so that $[a:b:-1]$ is the line $ax+by=1$). *When the points lie on one line, the three lines go through one point.*

[[collinear|Put them on one line]]

**So each theorem about points and lines, and which lies on which, has a second one, in which the two words are exchanged.** One need not prove it again, for the same numbers satisfy the same equations. That two points have one line in common becomes: two lines have one point in common. And Desargues' theorem turns into its own converse: if the sides of two triangles meet on one line, the lines through corresponding corners go through one point.

One can [draw to a point that is off the paper](R:dev.geo.infinity.duality.off-the-paper) like this, by solving the other problem.

At the beginning, the floor seemed to lose nearly everything on its way into the picture. But a circle, an ellipse, a parabola and a hyperbola had been four things because one line was treated differently from all others. In the picture it is a line like any other.

::inquiries
