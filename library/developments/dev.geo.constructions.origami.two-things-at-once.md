---
id: dev.geo.constructions.origami.two-things-at-once
title: What does one fold of paper add?
status: draft
commission: the reading "what-fold-paper-add" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.geo.constructions.origami.two-things-at-once/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: geo.constructions.gauss-wantzel, capability: recall}
  - {atom: fld.reach.one-root, capability: apply}
  - {atom: fld.galois.correspondence, capability: apply}
---

Take a sheet of squared paper and mark four things: the point $P=(1,1)$ and the line $y=-1$, the point $Q=(-1,-2)$ and the line $x=1$. Now fold the paper so that $P$ comes to lie on its line and, *at the same time*, $Q$ on its line. One has to move the sheet a little until both fit. Then press.

There are three ways to do this. [Only one of the three creases][^heptagon] rises from left to right. Its slope is $1.24697\ldots$

[^heptagon]: ![crease]
  The rising crease. It carries $P$ onto the line $y=-1$ and $Q$ onto the line $x=1$.

And this number is $2\cos\frac{360°}7$. With it one can draw a regular polygon with $7$ corners. No ruler and no compass can do this, however long one works.

:::write guess line
How can a single fold do what a compass cannot? Guess where the surplus comes from.
:::

## A fold is only a reflection

If one folds along a line, every point comes to lie on [its mirror image][^mirror]. And a mirror image can be found with ruler and compass: one draws a perpendicular and lays off a distance.

[^mirror]: Take a point that is not on the crease. The crease consists of all points that have the same distance from this point and from its image.

:::pause no
So folding brings nothing new?
+++
It brings nothing new if the crease is already known. Here nobody has told us the crease. We *look for* a line that does two things at once. To find it is the work, and the hands do it while they move the paper.
:::

Let us begin with one condition. Fold so that $P=(1,1)$ comes to lie on the line $y=-1$. That is easy, and it can be done in many ways: choose any point $P'$ of the line and fold $P$ onto $P'$. For each choice there is one crease. So a whole family of creases is left. Fold ten of them, and a curve appears [that all of them touch][^envelope].

[^envelope]: ![envelope]
  Creases that carry $P$ onto the line. They all touch one parabola.

This curve is [the parabola][^parabola] with the focus $P$ and the directrix $y=-1$. And the second condition gives a second parabola, with the focus $Q$ and the directrix $x=1$. The crease that we look for has to touch *both*.

[^parabola]: A point $T$ of the crease has the same distance from $P$ and $P'$. Exactly one point of the crease lies straight above $P'$. It has the same distance from $P$ and from the line, so it lies on the parabola. For every other point the way to $P'$ is longer than the way to the line. So these points lie outside.

## Two unknowns, two conditions

Let us count. A line that is not vertical has an equation $y=tx+u$ with two free numbers, the slope $t$ and the height $u$. Each condition should cost one of them. Then finitely many lines are left. Which equation do they have?

One needs the mirror image of a point $(x_0,y_0)$ at the line $y=tx+u$. Put $w=tx_0-y_0+u$. This is the height of the line above the point. [The image][^image] is

$$\left(x_0-\frac{2tw}{1+t^2},\ y_0+\frac{2w}{1+t^2}\right).$$

[^image]: The step from the point to the image is a multiple of $(-t,1)$, so perpendicular to the line. And half way, at $\left(x_0-\frac{tw}{1+t^2},y_0+\frac w{1+t^2}\right)$, one is on the line.

We take $P=(a,1)$ and the line $y=-1$, with any number $a$. The second coordinate of the image has to be $-1$, so $w=-(1+t^2)$. Here $w=ta-1+u$, and the condition becomes

$$u=-at-t^2 .$$

So for each slope there is exactly one crease that does the first thing. One parameter is gone.

:::pause
Now $Q=(c,b)$ and the line $x=-c$. Write down the second condition and insert $u$.
+++
The first coordinate of the image is $c-\frac{2tw}{1+t^2}$ with $w=tc-b+u$. It has to be $-c$, so $c(1+t^2)=t(tc-b+u)$. The term $ct^2$ cancels, and $c=t(u-b)$. Insert $u=-at-t^2$: this gives $c=-at^2-t^3-bt$, or
$$t^3+at^2+bt+c=0 .$$
:::

So here is the surplus. A circle and a line lead to an equation of degree $2$. Two circles with different centres do so too, because their quadratic parts cancel and a line is left. In our position the two conditions for one fold lead to an equation of degree $3$, and *the term $t^3$ stays*.

:::atom geo.constructions.origami | One fold solves a cubic equation
Let $a,b,c$ be real numbers with $c\ne0$. The folds that bring the point $(a,1)$ onto the line $y=-1$ and at the same time the point $(c,b)$ onto the line $x=-c$ have the creases
$$y=tx-at-t^2,\qquad\text{where }t\text{ is a real root of }t^3+at^2+bt+c=0 .$$
:::

A vertical crease is impossible here, since it would leave the height $1$ of the first point as it is.

::live fld-draw/fold

And how does a slope become a number on the axis? The crease meets the vertical lines $x=0$ and $x=1$ at two heights. Their difference is $t$.

::drills crease

## Old problems in one stroke

*The cube.* For $\sqrt[3]2$ take $t^3-2=0$, so $a=b=0$ and $c=-2$. One folds $(0,1)$ onto the line $y=-1$ and $(-2,0)$ onto the line $x=2$. There is exactly one crease, and its slope is $\sqrt[3]2$.

*Three equal parts of an angle.* From $\cos3\varphi=4\cos^3\varphi-3\cos\varphi$ one sees that $t=2\cos\frac\alpha3$ satisfies $t^3-3t-2\cos\alpha=0$. For $0<\alpha\le180°$ the number $2\cos\frac\alpha3$ is [the largest solution][^largest]. So one takes the steepest of the rising creases. Only for $\alpha=90°$ is the last coefficient $0$, and there no fold is needed, since $30°$ can be drawn.

[^largest]: Let $t=2\cos\frac\alpha3$. As $\frac\alpha3\le60°$, we have $t\ge1$. For $x>t$ the difference $(x^3-3x)-(t^3-3t)=(x-t)(x^2+xt+t^2-3)$ is positive, since $x^2+xt+t^2>3t^2\ge3$. So no larger number is a solution.

*The heptagon.* Let $\zeta$ be the first corner and $t=\zeta+\zeta^{-1}=2\cos\frac{360°}7$. Then $t^2=\zeta^2+\zeta^{-2}+2$ and $t^3=\zeta^3+\zeta^{-3}+3t$. All seven corners have the sum $0$.

:::pause
Find the cubic equation of $t$ from this. Then compare it with the fold at the beginning.
+++
$0=1+(\zeta+\zeta^{-1})+(\zeta^2+\zeta^{-2})+(\zeta^3+\zeta^{-3})=1+t+(t^2-2)+(t^3-3t)$. So $t^3+t^2-2t-1=0$, with $a=1$, $b=-2$, $c=-1$. These are the point $(1,1)$ with the line $y=-1$ and the point $(-1,-2)$ with the line $x=1$. The other two creases have the slopes $2\cos\frac{2\cdot360°}7$ and $2\cos\frac{3\cdot360°}7$. Both are negative.
:::

The fold is not the only tool of this kind. Archimedes made [two marks on his ruler][^marked] and let it slide until both fitted. This, too, does two things at once.

[^marked]: ![marked]
  Between the marks $C$ and $D$ lies the radius of the circle. Let the angle at $O$, between $OB$ and the line to the right, be smaller than $135°$. The ruler passes through $B$, and the marks slide until $D$ is on the line to the left of $O$ and $C$ on the circle, between $D$ and $B$. Then the angle at $D$ is a third of the angle at $O$. [The trisection of Archimedes](/atom/geo.constructions.marked-ruler)

## Can one now draw everything?

One could think that with folds one gets further and further. But a tool also has a field. Suppose that all marks have coordinates in a field $F$ of real numbers, and that one folds a point $P$ onto a line $g$ and a point $Q$ onto a line $h$, in any position. What does the new crease cost?

We have calculated one position with two convenient lines. For the general one the plan is the same. Each condition is [one equation][^general] for $t$ and $u$, and $u$ occurs in it only to the first power. So one can remove $u$, and an equation for $t$ of degree at most $3$ is left.

[^general]: If $g$ has the equation $\alpha x+\beta y+\gamma=0$, and $A$ is the value of the left side at $P$, the condition is $(1+t^2)A+2w(\beta-\alpha t)=0$. Multiply it by the factor $\beta'-\alpha't$ of the other condition, and the other way round, and subtract. As the difference of the two heights $w-w'$ does not contain $u$, the unknown $u$ is gone.

:::atom fld.reach.fold-degree | A fold costs at most a cubic equation
Let $P,Q,g,h$ be given by numbers of a field $F\subseteq\mathbb{R}$, and suppose that only finitely many creases bring $P$ onto $g$ and $Q$ onto $h$. Then each of them is a vertical line $x=m$ with $m\in F$, or a line $y=tx+u$, where $t$ has a degree of at most $3$ over $F$, and $u\in F(t)$.
:::

:::pause yes
"Only finitely many creases" stands among the hypotheses. Is this ever violated? Think of $P=Q$, $g=h$, or of points that already lie on their lines.
+++
Yes. For $P=Q$ and $g=h$ there is only one condition, and a whole family of creases is left. Or let $P$ lie on $g$ and $Q$ on $h$, where $g$ and $h$ are parallel. Then every crease that is perpendicular to them does both. In such cases one could choose a crease freely, and a free choice does not determine a new number. So the rule allows a fold only if it is one of finitely many.
:::

So behind each drawing with folds there is a tower of real fields again, now with steps of degree $2$ or $3$. A number that can be reached has a degree of the form $2^a3^b$ with integers $a,b\ge0$.

For $11$ corners the number $2\cos\frac{360°}{11}$ has the degree $5$. So this polygon remains out of reach, however many folds one makes. For $13$ corners the degree is $6$, and there is no objection. But is $6$ *enough*? From the ladders we know that one must be careful here.

## Why the polygons behave well

For the ladder in the alley, the degree was a power of $2$, and still there was no field half way. For polygons this cannot happen. The reason is the group.

The field $\mathbb{Q}(\zeta)$ of all $n$th roots of unity has as its symmetries the maps $\zeta\mapsto\zeta^m$ with $m$ coprime to $n$. There are $\varphi(n)$ of them, [and they commute][^commute]: first $m$ and then $k$ gives the same as first $k$ and then $m$. The number $c=2\cos\frac{360°}n$ lies in the real part of this field, and $M=\mathbb{Q}(c)$ has the degree $\frac{\varphi(n)}2$. The symmetries of $M$ are the restrictions of these maps, $\frac{\varphi(n)}2$ of them, and they commute as well.

[^commute]: $(\zeta^m)^k=\zeta^{mk}=(\zeta^k)^m$. That there are really $\varphi(n)$ symmetries for every $n$ is a theorem on its own. [Fields of roots of unity](/atom/fld.galois.cyclotomic)

A finite commutative group has a subgroup whose index is a prime number, unless it has only one element. Apply this to the group of $M$. In the subgroup there is one again, and so on. So one gets a chain of fields from $\mathbb{Q}$ to $M$, and the degree of each step is a prime. If $\varphi(n)=2^a3^b$ with integers $a,b\ge0$, only the primes $2$ and $3$ can occur.

:::pause
Finish the proof: why can one now reach $c$ with folds? Which equation belongs to a step of degree $3$, and why does it have a real solution that helps?
+++
All fields of the chain lie in $M$, so they are real. A step of degree $2$ is one square root of a positive number. A step of degree $3$ is generated by a number $t$ of the larger field, and $t$ satisfies a cubic equation with coefficients in the smaller one. As $t$ is real, it is the slope of a crease. (Its constant coefficient is not $0$, because the equation is irreducible.) So one climbs from field to field until one reaches $c$.
:::

:::atom fld.reach.fold-polygons | The polygons for folds
Let $n\ge3$. The regular polygon with $n$ corners can be drawn with ruler, compass and folds if and only if $\varphi(n)=2^a3^b$ for some integers $a,b\ge0$.
:::

So $7$, $9$, $13$ and $19$ corners can be drawn. The first number that is missing is $11$.

::drills degrees

:::recall guess
This was your guess about the surplus of the fold. Compare it with the two circles whose quadratic parts cancel.
:::

:::write whole-proof proof | The crease and its equation, with nothing in front of you
Let $a,b,c$ be real numbers, $c\ne0$. Prove: a line $\ell$ carries $(a,1)$ onto the line $y=-1$ and $(c,b)$ onto the line $x=-c$ if and only if $\ell$ has an equation $y=tx-at-t^2$ with $t^3+at^2+bt+c=0$.
+++ hint
First exclude vertical lines. Then use that the step from a point to its mirror image is perpendicular to the line, and that its middle lies on the line.
+++
A reflection at a vertical line does not change the second coordinate, so it does not carry $(a,1)$ onto $y=-1$. So $\ell$ has an equation $y=tx+u$. The mirror image of $(x_0,y_0)$ is $(x_0-\lambda t,\,y_0+\lambda)$ with a number $\lambda$ for which the middle lies on $\ell$: $y_0+\frac\lambda2=t\left(x_0-\frac{\lambda t}2\right)+u$, that is, $\frac\lambda2(1+t^2)=tx_0-y_0+u$.

*First condition.* The image of $(a,1)$ has the second coordinate $-1$ exactly if $\lambda=-2$, so exactly if $-(1+t^2)=ta-1+u$, that is, $u=-at-t^2$.

*Second condition.* The image of $(c,b)$ has the first coordinate $-c$ exactly if $\lambda t=2c$. Multiply by $\frac{1+t^2}2\ne0$: this is the same as $t(tc-b+u)=c(1+t^2)$, that is, $t(u-b)=c$. With $u=-at-t^2$ this becomes $-at^2-t^3-bt=c$, the cubic equation.

So both conditions together hold exactly if $u=-at-t^2$ and $t^3+at^2+bt+c=0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A fold is a reflection. The new thing is that one finds the crease by two conditions at once.
- A line has two parameters. If the first point is not on its line, the first condition leaves a family that touches a parabola. With the two perpendicular lines of our position the second one leaves a cubic equation. In any position with only finitely many creases, a vertical crease $x=m$ has its $m$ in the field $F$ of the marks, and the slope of every other one has a degree of at most $3$ over $F$.
- One fold gives $\sqrt[3]2$, a third of an angle, or the heptagon.
- A fold costs a step of degree at most $3$. So with $11$ corners it is over.
- For regular polygons the degree is also enough, because the symmetries of the field of the cosine commute.
:::

## Problems

::problem x.fld.reach.fold-nine

:::write two-roots proof | Folds with one condition, folds with none
(a) Which folds carry a given point $P$ onto a given point $P'\ne P$? Which ones carry a given line onto itself?

(b) A point $P$, a line $g$ with $P\notin g$ and a second point $R\neq P$ are given. One folds so that the crease passes through $R$ and $P$ comes to lie on $g$. How many such creases can there be? Show that ruler and compass can find them.

(c) Use (b) to find $\sqrt d$ for $d>0$ with $P=(0,1)$, $g$ the line $y=-1$ and $R=(0,-d)$.
+++ hint
In (b), where can the image of $P$ be, if $R$ stays where it is?
+++
(a) Only the crease that is the perpendicular through the middle of $PP'$. A line $g$ comes onto itself exactly if one folds along $g$ or along a perpendicular to $g$. That these two do it is clear. Conversely, let the crease be different from $g$, and take a point of $g$ that is not on the crease. Its image is another point of $g$. The crease is the perpendicular through the middle of the two points, so it is perpendicular to $g$.

(b) The point $R$ stays in its place, so the image $P'$ has the same distance from $R$ as $P$. So $P'$ is a common point of $g$ and the circle around $R$ through $P$. As $P\notin g$, we have $P'\ne P$, and the crease is the perpendicular through the middle of $PP'$. It passes through $R$, since $R$ has the same distance from both. So there are as many creases as common points: $0$, $1$ or $2$. All this is done with ruler and compass.

(c) For $a=0$ the creases for $P$ and $g$ are $y=tx-t^2$. Such a crease passes through $(0,-d)$ exactly if $t^2=d$. So there are two of them, with the slopes $\sqrt d$ and $-\sqrt d$.
:::

:::write how-many proof | How many creases?
Take the cubic equation $t^3+bt+c=0$ with $c\ne0$, so $a=0$.

(a) Show that there is always at least one crease.

(b) Show that there are three creases exactly if $4b^3+27c^2<0$, and two exactly if $4b^3+27c^2=0$.

(c) What happens with the creases if $c=0$? Compare the equation with the folds themselves.
+++ hint
For $b<0$ look at the values of $t^3+bt+c$ at the two points where the derivative is $0$.
+++
(a) For large $t$ the left side is positive, for large $-t$ negative. So it has a real root.

(b) If $b\ge0$, the left side is strictly increasing, and there is exactly one root. In this case $4b^3+27c^2>0$, as $c\ne0$. Let $b<0$ and $s=\sqrt{-\frac b3}$. The function $f(t)=t^3+bt+c$ increases up to $-s$, decreases to $s$ and increases again. We have $f(\pm s)=\pm s(s^2+b)+c=c\pm\frac{2bs}3$, so $f(s)f(-s)=c^2-\frac{4b^2s^2}9=c^2+\frac{4b^3}{27}$. If this is negative, then $f(-s)>0>f(s)$ and there are three roots. If it is $0$, one of the values is $0$. Then there are two different roots, because $f(-s)\ne f(s)$. If it is positive, both values have the same sign, and there is one root.

(c) For $c=0$ the point $Q=(0,b)$ lies on its line $x=0$. The second condition is $t(u-b)=0$. So either $t=0$, and the crease is horizontal, or $u=b$, and the crease passes through $Q$. With $u=-t^2$ from the first condition one gets the crease $y=0$, and for $b<0$ the two creases with $t^2=-b$. The equation $t^3+bt=0$ says the same. So the creases still belong to the different real roots if $c=0$. The count in (b) also holds, with one exception: for $b=c=0$ the number $4b^3+27c^2$ is $0$, but $t^3=0$ has only one root, and there is only the crease $y=0$.
:::
