---
id: dev.fld.draw.criterion.what-a-stroke-solves
title: What does each stroke of the pencil solve?
status: draft
commission: the reading "what-each-stroke-pencil-solve" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.fld.draw.criterion.what-a-stroke-solves/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: fld.extensions.product-basis, capability: recall}
---

Solve $x^2-5x+6=0$ in this way. Mark the points $(0,1)$ and $(5,6)$ on squared paper. Draw the circle that has the segment between them as a diameter. Look where it meets the horizontal axis: at $2$ and at $3$. These are the solutions.

Now $x^2-x-1=0$. Take $(0,1)$ and $(1,-1)$. [The circle][^carlyle] meets the axis at $1.618\ldots$ and at $-0.618\ldots$. Again these are the solutions, and nobody has taken a square root.

[^carlyle]: ![carlyle]
  The circle for $x^2-x-1=0$. The diameter leads from $(0,1)$ to $(1,-1)$. On the axis the circle marks the two solutions.

:::write guess line
Which equations can one solve by drawing with a ruler and a compass? What about $x^3=2$? Guess, and say what your guess rests on.
:::

## Why the circle knows the answer

The recipe is: for $x^2-sx+q=0$ take the diameter from $(0,1)$ to $(s,q)$. If there are real solutions, their sum and their product are the coordinates of its end, for $(X-r)(X-t)=X^2-(r+t)X+rt$. (If the circle only touches the axis, the solution counts twice.)

::live fld-draw/circle

When does a point $(x,0)$ lie on the circle? By Thales, when the diameter is seen from it [under a right angle][^thales], or when it is one of the two ends. In both cases the vectors from $(x,0)$ to the two ends have the dot product $0$. They are $(-x,1)$ and $(s-x,q)$.

[^thales]: Let $m$ be the middle of the diameter from $u$ to $v$, and $w=\frac{u-v}2$. Then $(z-u)\cdot(z-v)=|z-m|^2-|w|^2$. This is $0$ exactly if $z$ has the distance $|w|$ from $m$, the radius. So the ends need no separate case: there one of the two vectors is $0$.

:::pause
Write down that the dot product of these two vectors is $0$.
+++
$(-x)(s-x)+1\cdot q=0$, that is, $x^2-sx+q=0$. So the points $(x,0)$ on the circle are exactly the ones with this equation.
:::

:::atom geo.constructions.carlyle | A circle that solves an equation
Let $s$ and $q$ be real numbers. The circle with the diameter from $(0,1)$ to $(s,q)$ goes through $(x,0)$ if and only if $x^2-sx+q=0$.
:::

If the circle misses the axis, there is no real solution. For $s=0$ and $q=1$ the two ends are the same point. The radius is $0$, and the circle is only the point $(0,1)$. It misses the axis too, and $x^2+1=0$ has no real solution.

So ruler and compass find all real solutions of every quadratic equation whose coefficients are already on the paper. In particular they find $\sqrt d$ for each number $d>0$ that is there: it is the positive solution of $x^2-d=0$.

::drills circle

## The rules of the game

What does "one can draw it" mean? We need exact rules, or we shall never know what is impossible.

:::atom fld.draw.rules | The rules
At the beginning two points are marked, $(0,0)$ and $(1,0)$. Then one may

- draw the line through two different marks,
- draw the circle around a mark that goes through a mark (if it is the same one, the circle is only this point),
- mark a point in which two different figures meet that are already drawn.

After finitely many moves one stops. A real number $z$ *can be drawn* if the point $(z,0)$ can be marked.
:::

The usual word for such a number is *constructible*. The ruler [has no scale][^scale], and one may not guess or slide. A point becomes two numbers, and one can always draw the [perpendiculars][^perpendicular] to the axes. A circle around $(0,0)$ [carries a number][^carry] from one axis to the other. So a point can be marked exactly if both its coordinates can be drawn.

[^carry]: The circle around $(0,0)$ through $(0,y)$ meets the horizontal axis at $(y,0)$ and $(-y,0)$, and the one through $(y,0)$ meets the vertical axis at $(0,y)$ and $(0,-y)$. For $y=0$ there is nothing to do. If $(x,y)$ is marked, the perpendiculars to the axes give $(x,0)$ and $(0,y)$, and then $(y,0)$. Conversely, if $(x,0)$ and $(y,0)$ are marked, one gets $(0,y)$, and the perpendiculars to the axes at $(x,0)$ and $(0,y)$ meet in $(x,y)$.

[^scale]: If only one length were marked on it, how much could one still draw, even without a compass? [Can a stick of length one replace the compass?](/read/dev.fld.reach.totally-real.the-other-picture)

[^perpendicular]: The circles around two points $A,B$ through each other meet in two points. The line through these is perpendicular to $AB$ and halves it. Now let any mark $P$ be given. At most one of $A,B$ is the foot of the perpendicular from $P$ to the line $AB$. So the circle around $P$ through $A$ or the one through $B$ meets the line in two points. The line that halves the segment between them and is perpendicular to it goes through $P$. The perpendicular to this one through $P$ is the parallel to $AB$ (or $AB$ itself). Parallels also carry a length: for the marks $P,Q$ and a mark $A$ that is not on the line $PQ$, the parallel to $PQ$ through $A$ and the parallel to $PA$ through $Q$ meet in a point whose distance from $A$ is that of $P$ and $Q$. If $A$ is on the line, do it twice, with a detour over a mark beside the line.

What can one calculate with these tools? Lengths can be added and subtracted by the compass. Products and quotients come from [parallels][^products]. And square roots we have just seen. So:

[^products]: ![products]
  The line from $(1,0)$ to $(0,b)$, and the parallel to it through $(a,0)$. Both have the slope $-b$. So the second one is $y=b(a-x)$, and it meets the other axis at $ab$. For $b\ne0$ the line with the same slope through $(0,a)$ meets the first axis at $\frac ab$.

:::atom fld.draw.arithmetic | One can calculate by drawing
The numbers that can be drawn form a field inside $\mathbb{R}$. With each $d\ge0$ it also contains $\sqrt d$.
:::

All rational numbers can be drawn, therefore, and also a monster like $\sqrt{2+\sqrt{3+\sqrt5}}-\frac17\sqrt{11}$. One needs patience, but no idea.

## What one stroke costs

Now the other direction. What can one *not* get? Let us look at a drawing in the middle of the work. Some points are marked, and their coordinates lie in some field $F$ of real numbers. At the beginning $F=\mathbb{Q}$ is large enough. One makes a move. How far does it lead out of $F$?

*Lines and circles* do not lead out. The line through two marks has [an equation][^equations] $ax+by+c=0$ with $a,b,c\in F$, and a circle around one mark through another has an equation $x^2+y^2+ax+by+c=0$ with $a,b,c\in F$.

[^equations]: The circle around $(u,v)$ through $(s,t)$ has the equation $(x-u)^2+(y-v)^2=(s-u)^2+(t-v)^2$. One only has to multiply out.

Something new can appear only when a *common point* is marked.

- Two lines. One solves two linear equations. This needs only the four operations, so the point has its coordinates in $F$.
- A line and a circle. One solves the equation of the line for one coordinate and inserts it into that of the circle. A quadratic equation is left. With $\sqrt d$ for *one* number $d\in F$ one gets both coordinates. If $d$ is the square of a number in $F$, nothing new is needed.

:::pause no
Two circles. Now there are two equations of degree $2$ with two unknowns. Two such equations can lead to an equation of degree $4$. The parabolas $y=x^2$ and $y^2=2x$ meet at $x=\sqrt[3]2$. Can two circles do something like this?
+++
No. Subtract the two equations. Both begin with $x^2+y^2$, and this disappears. What is left is
$$(a-a')x+(b-b')y+(c-c')=0 .$$
Two different circles with a common point have different centres. So $a-a'$ and $b-b'$ are not both $0$, and this is the equation of [a line][^radical]. The common points of the two circles are the common points of one of them with this line. So we are back at the second case.
:::

[^radical]: ![radical]
  Two circles and the line that is left when one subtracts their equations. It goes through both common points.

So the compass has no secret. All circles have the same beginning $x^2+y^2$, and that is their weakness.

:::atom fld.reach.one-root | One stroke, one square root
Let $F$ be a field of real numbers. Let two different figures be given, lines or circles with a radius greater than $0$, with coefficients in $F$, and let $p$ be a common point of the two. Then there is a $d\in F$ with $d\ge0$ such that both coordinates of $p$ lie in
$$F(\sqrt d)=\{u+v\sqrt d:u,v\in F\} .$$
For two lines $F$ itself is enough.
:::

If a circle has the radius $0$, its only point is its centre $\left(-\frac a2,-\frac b2\right)$, and this has its coordinates in $F$ already.

::drills stroke

## The tower

Put the moves one after the other. The drawing begins in $\mathbb{Q}$. Each new mark either stays in the field that one has, or it needs one real square root, and then the field becomes twice as large: $F(\sqrt d)$ has the degree $2$ over $F$ if $\sqrt d$ is not in $F$. So behind every drawing there is a *tower* of real fields

$$\begin{gathered}\mathbb{Q}=F_0\subset F_1\subset F_2\subset\dots\subset F_r,\\F_{i+1}=F_i(\sqrt{d_i})\ \text{ with }d_i\in F_i,\ d_i>0 .\end{gathered}$$

And conversely, all numbers in such a tower can be drawn, since one can calculate and take square roots.

:::pause
Prove the converse in detail. Suppose that all numbers of $F_i$ can be drawn. Why can all numbers of $F_{i+1}$ be drawn?
+++
$d_i\in F_i$ can be drawn and is positive, so $\sqrt{d_i}$ can be drawn. An element of $F_{i+1}$ is $u+v\sqrt{d_i}$ with $u,v\in F_i$. The numbers that can be drawn form a field, so this sum can be drawn too.
:::

:::atom fld.draw.criterion | What can be drawn
A real number can be drawn with ruler and compass if and only if it lies in the last field of a tower
$$\mathbb{Q}=F_0\subset F_1\subset\dots\subset F_r$$
of real fields in which each step has degree $2$.
:::

Here the last statement speaks of "steps of degree $2$" and not of square roots. It is the same: an extension of degree $2$ is generated by [a root of a quadratic equation][^degree], and by completing the square one gets it with one square root.

[^degree]: An element outside $F$ has degree $2$ over $F$, so it satisfies a quadratic equation. [What can one new element satisfy?](/read/dev.fld.extensions.one-element.one-equation-or-none)

:::pause yes
In the tower all fields are *real*. The number $z=\sqrt{3+4i}+\sqrt{3-4i}$, with $i^2=-1$, is real, if one takes the two roots with a positive real part. Can it be drawn?
+++
Yes, it is $4$: $(2+i)^2=3+4i$ and $(2-i)^2=3-4i$. In general a complex square root is not worse than two real ones. Let $b\ne0$, $R=\sqrt{a^2+b^2}$ and $u=\sqrt{\frac{R+a}2}$. As $R>|a|$, we have $u>0$. With $v=\frac b{2u}$ one gets $u^2-v^2=a$ and $2uv=b$, so $(u+iv)^2=a+bi$. For $b=0$ one real root is enough. So one may calculate with complex numbers on the way.
:::

So a question about drawing has become a question about numbers. A pencil never appears in it again. Whether $x^3=2$ can be solved by drawing now means: does $\sqrt[3]2$ lie in such a tower? [It does not, and its degree shows it](/read/dev.fld.draw.required.out-of-reach).

::drills tower

:::recall guess
This was your guess. What would you now want to know about $\sqrt[3]2$, to decide whether it can be drawn?
:::

:::write whole-proof proof | One stroke, with nothing in front of you
Let $F$ be a field of real numbers, and let two different circles have the equations $x^2+y^2+ax+by+c=0$ and $x^2+y^2+a'x+b'y+c'=0$ with coefficients in $F$. Let $p=(x,y)$ be a common point. Prove that there is a $d\in F$, $d\ge0$, with $x,y\in F(\sqrt d)$.
+++ hint
Find a line with coefficients in $F$ on which $p$ lies.
+++ hint
You divide by a sum of two squares. Why is it not $0$?
+++
Subtract the equations. For $p$ we get $Ax+By+C=0$ with $A=a-a'$, $B=b-b'$, $C=c-c'$ in $F$. If $A=B=0$, then $C=0$ as well, because $p$ exists, and the circles would be equal. So $A\ne0$ or $B\ne0$. By exchanging the coordinates if necessary we may suppose $B\ne0$. Then $y=mx+r$ with $m=-\frac AB$ and $r=-\frac CB$ in $F$.

Insert this into the first equation. The result is $(1+m^2)x^2+B_1x+C_1=0$ with $B_1,C_1\in F$. Here $1+m^2>0$. Let $d=B_1^2-4(1+m^2)C_1\in F$. Multiply the equation by $4(1+m^2)$ and complete the square: $\bigl(2(1+m^2)x+B_1\bigr)^2=d$. As $x$ is real, $d\ge0$, and $2(1+m^2)x+B_1=\pm\sqrt d$. So $x\in F(\sqrt d)$, and then $y=mx+r\in F(\sqrt d)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The circle with the diameter from $(0,1)$ to $(s,q)$ marks the real solutions of $x^2-sx+q=0$ on the axis.
- The coordinates of the marks lie in some real field. Lines and circles do not lead out of it. A new common point costs at most one square root.
- Two circles can do no more than a line and a circle, because $x^2+y^2$ cancels.
- A real number can be drawn exactly if it lies in the last field of a finite tower of real fields that begins with $\mathbb{Q}$ and has only steps of degree $2$.
- To see what is impossible, first write down exactly what is allowed.
:::

## Problems

::problem x.fld.reach.three-curves

:::write three-circles proof | The three lines of three circles
Let three circles be given, no two of them with the same centre. For each two of them subtract the equations. This gives three lines.

(a) Show that the three lines have a common point, or are parallel, or are all equal.

(b) Two of the circles do not meet. What does their line still tell? Show that a point $z$ lies on it exactly if $|z-m|^2-r^2$ has the same value for both circles, where $m$ is the centre and $r$ the radius.

(c) How can one draw the line of two circles that do not meet, with the help of a third circle?
+++ hint
Let $f_1,f_2,f_3$ be the left sides of the three equations. What is $(f_1-f_2)+(f_2-f_3)+(f_3-f_1)$?
+++
(a) Let $f_i=x^2+y^2+a_ix+b_iy+c_i$. The lines are $f_1-f_2=0$, $f_2-f_3=0$ and $f_3-f_1=0$. The coefficients of $x$ and $y$ are not both $0$, as the centres are different. If a point lies on two of the lines, for example $f_1=f_2$ and $f_2=f_3$ there, then also $f_3=f_1$, so it lies on the third. So if two of the lines meet in exactly one point, all three go through it. If no two of them meet in exactly one point, any two are parallel or equal. If two are equal, each of their points lies on the third one, so all three are equal. Otherwise all three are different and parallel.

(b) The circle with the centre $m$ and the radius $r$ has the equation $f(z)=|z-m|^2-r^2=0$, and this $f$ begins with $x^2+y^2$. So $f_1-f_2=0$ says that both values are equal. If $r>0$ and $z$ lies outside the circle, the value is the square of the length of a tangent from $z$. For the tangent touches the circle at a point $T$, and the angle at $T$ between $Tm$ and $Tz$ is a right one. So $|z-T|^2=|z-m|^2-r^2$ by Pythagoras. For $r=0$ the value is just $|z-m|^2$.

(c) Let the centres be $m_1,m_2$. Let $A$ be a point in which the line $m_1m_2$ meets the first circle, and $B$ one in which it meets the second. As the circles do not meet, $A\ne B$. Let $C$ be a common point of the circles around $A$ through $B$ and around $B$ through $A$. It is not on the line $m_1m_2$, and $CA=CB$. So the circle around $C$ through $A$ also goes through $B$. This is the third circle. Its line with the first circle goes through $A$, and its line with the second goes through $B$. They are perpendicular to $m_1C$ and to $m_2C$, so one can draw them, and they are not parallel. They meet in a point, and by (a) this lies on the line that we look for. The latter is perpendicular to the line through the two centres. So it can be drawn through the point.
:::

:::write no-more-than-two proof | How many square roots does a sum need?
(a) Show that $\sqrt2+\sqrt3+\sqrt6$ lies in a field that one gets from $\mathbb{Q}$ with two real square roots.

(b) Show that $z=\sqrt{5+2\sqrt6}$ can be written without a square root inside a square root.

(c) Let $a,b$ be rational, $b>0$ not the square of a rational number, and $a+\sqrt b>0$. Suppose that $a^2-b$ is the square of a rational number $c\ge0$, and $a>0$. Show that $\sqrt{a+\sqrt b}=\sqrt{\frac{a+c}2}+\sqrt{\frac{a-c}2}$.
+++ hint
For (c), square the right side.
+++
(a) $\sqrt6=\sqrt2\sqrt3$, so all three lie in $\mathbb{Q}(\sqrt2)(\sqrt3)$.

(b) $(\sqrt2+\sqrt3)^2=5+2\sqrt6$, and $\sqrt2+\sqrt3>0$. So $z=\sqrt2+\sqrt3$.

(c) From $c^2=a^2-b<a^2$ and $a>0$, $c\ge0$ we get $c<a$. So both numbers under the roots on the right are positive. The square of the right side is $\frac{a+c}2+\frac{a-c}2+2\sqrt{\frac{a^2-c^2}4}=a+\sqrt{a^2-c^2}=a+\sqrt b$. The right side is positive, so it is $\sqrt{a+\sqrt b}$.
:::
