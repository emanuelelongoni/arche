---
id: dev.set.complex.turn.three-squares
title: Why do angles add when numbers are multiplied?
status: draft
commission: the reading "why-angles-add" of the inquiry "quarter-turns" in docs/proposals/levels
mathematics: dev.set.complex.turn.three-squares/mathematics.yaml
assumes: [dev.set.complex.field.two-quarter-turns]
raised: 2027-01-01
mathematics-changed: yes
---

[Three equal squares][^squares] stand side by side. From the corner at the lower left one draws three lines: the diagonal of the first square, the diagonal of the first two together, and the diagonal of all three.

[^squares]: ![squares]
  Three squares and three lines from one corner.

Each line makes an angle with the ground.

:::write guess line
How large are the three angles together? The first one is half a right angle. Guess the sum before you measure or calculate anything.
:::

A protractor would say: about ninety degrees. But about is not a proof, and it does not say *why*. Here is a proof. It has one line:
$$(1+i)(2+i)(3+i)=(1+3i)(3+i)=10\,i .$$

What have three numbers to do with three angles? This page is about that.

## The turned cross

[We have said what multiplying by a complex number means][^before]. Let $z$ and $w=a+bi$ be numbers other than $0$. Then $w$ says to the arrow $z$: take $a$ times the arrow, and add $b$ times the arrow turned by a quarter to the left. So
$$wz=a\cdot z+b\cdot iz .$$

[^before]: [What is a number that turns the plane?](/read/dev.set.complex.field.two-quarter-turns) There it is also shown that lengths are multiplied, $|wz|=|w||z|$.

Put this beside $w$ itself:
$$w=a\cdot 1+b\cdot i .$$

These are the same two numbers $a$ and $b$, but with other arrows. The arrows $1$ and $i$ form a cross. The arrows $z$ and $iz$ form a cross as well, because $iz$ is as long as $z$ and stands at a right angle to it, on the left.

:::figure cross
On the left the point $w$ in the cross of $1$ and $i$. On the right the point $wz$ in the cross of $z$ and $iz$. The second drawing is the first one, turned and enlarged.
:::

:::write cross proof | One drawing, turned
Let $z$ and $w$ be numbers other than $0$. Explain with the figure: to go from the direction of $1$ to that of $w$, one turns by the same angle as to go from the direction of $z$ to that of $wz$.
+++ hint
By which movement does the second cross arise from the first?
+++
Turn the first cross until the arrow $1$ has the direction of $z$, and stretch it by the factor $|z|$. Then $1$ has become $z$, and $i$, which is a quarter turn further on the left and as long as $1$, has become $iz$. The point $w$ of the first cross lies $a$ steps along one arm and $b$ steps along the other one. After the movement it still does, but the arms are now $z$ and $iz$. So $w$ has become $a\cdot z+b\cdot iz=wz$.

Turning and stretching the whole drawing changes no angle in it. The angle from $1$ to $w$ has become the angle from $z$ to $wz$.
:::

So one single movement does it all. It carries $1$ to $z$. Then it must carry $i$ to $iz$, because a quarter turn stays a quarter turn. And then it carries every point that is described by steps along $1$ and $i$ to the point with the same steps along $z$ and $iz$. *The product $wz$ stands to $z$ as $w$ stands to $1$.*

Now follow the angle from the beginning. From $1$ to $z$ one turns by the angle of $z$, and from there to $wz$ once more, by the angle of $w$. So the angle of the product is the sum.

(In part (c) below $z\mapsto\ldots$ is read "$z$ goes to …".)

:::atom set.complex.turn | To multiply is to turn and to stretch
The *angle* of a number $z\ne0$ is the angle by which one turns from the direction of $1$ to the left until one has the direction of $z$. It is only determined up to whole turns.

(a) Multiplying by $w\ne0$ turns the plane about $0$ by the angle of $w$ and stretches it by the factor $|w|$.

(b) For $z,w\ne0$ the angle of $zw$ is the sum of the angles of $z$ and of $w$, up to whole turns.

(c) If $|u|=1$, then $z\mapsto c+u(z-c)$ is the turn about the point $c$ by the angle of $u$. For $u\ne1$ every map $z\mapsto uz+b$ is such a turn, about $c=\frac b{1-u}$.
:::

The angle is also called the *argument* of $z$. The remark on whole turns is not a formality. The number $-1$ has the angle $180°$, but also $540°$. For $(-1)(-1)=1$ the angles give $360°$, and the angle of $1$ is $0°$. That is right, *up to a whole turn*.

::drills read-angles

## Back to the squares

The three lines point to $1+i$, $2+i$ and $3+i$. The product of these numbers is $10i$, and this points straight up. So the sum of the three angles is a right angle, up to whole turns.

:::pause
One must still exclude a right angle and one or more whole turns. Why is that easy here?
+++
Each of the three angles is larger than $0$ and at most half a right angle. So the sum is less than two right angles, and a whole turn does not fit in.
:::

:::recall guess
The three angles together are *exactly* one right angle.
:::

Now that the reason is known, one can see it on squared paper. The first angle is half a right angle. So the two others must make the other half.

:::figure on-paper
Walk three steps with the arrow $2+i$. Then turn to the left by a right angle and walk one step of the same length. Seen from the slanted way, you have gone three along and one up. So you have added the angle of $3+i$. And you stand on the diagonal.
:::

A protractor could never have told us this. It knows angles only nearly. But if the coordinates of the factors are whole numbers, the coordinates of the product are known exactly, and a number lies on the upright axis only if its real part *is* zero and not merely small.

::live set-complex/protractor

:::pause
The angles of $6+5i$, $7+4i$ and $8+3i$, each taken between $0°$ and $90°$, add up to almost $90°$. What does the product say?
+++
$(6+5i)(7+4i)=22+59i$, and $(22+59i)(8+3i)=-1+538i$. The real part is $-1$ and not $0$. So the sum is a little more than a right angle, by about a tenth of a degree. No drawing on this paper would show it.
:::

Is the row of squares at the beginning one of many, or is it something special?

:::write only proof | Is there another row?
Take a longer row, and draw lines from the lower left corner to any three upper corners $a+i$, $b+i$, $c+i$ with whole $a,b,c\ge1$. Two of them may be equal. For which choices do the three angles make exactly a right angle?
+++ hint
What is the real part of $(a+i)(b+i)(c+i)$?
+++
The real part is $abc-a-b-c$. Each angle is larger than $0°$ and at most $45°$, so the sum is larger than $0°$ and at most $135°$. In this range only $90°$ belongs to a number with the real part $0$. So the question is: *which three whole numbers have a sum that is equal to their product?*

Let $a\le b\le c$. Then $abc=a+b+c\le3c$, so $ab\le3$. If $a=b=1$, we would have $c=2+c$. If $a=1$ and $b=2$, then $2c=3+c$, so $c=3$. If $a=1$ and $b=3$, then $3c=4+c$, so $c=2$, but $c$ should not be smaller than $b$. *So $1,2,3$ is the only choice.*
:::

::drills exact

## Formulas that one may forget

Many people learn formulas for the cosine and the sine of a sum and forget them again. Now we need not remember them.

A number of length $1$ with the angle $\alpha$ is $\cos\alpha+i\sin\alpha$, because its point lies on the circle round $0$ with the radius $1$. Such numbers only turn.

:::pause
Multiply $\cos\alpha+i\sin\alpha$ by $\cos\beta+i\sin\beta$ in two ways: with the angles, and by multiplying out.
+++
With the angles: the product has length $1$ and the angle $\alpha+\beta$, so it is $\cos(\alpha+\beta)+i\sin(\alpha+\beta)$. Multiplied out, with $i\cdot i=-1$, it is
$$\begin{aligned}&(\cos\alpha\cos\beta-\sin\alpha\sin\beta)\\&+i\,(\sin\alpha\cos\beta+\cos\alpha\sin\beta) .\end{aligned}$$
Two complex numbers are equal only if both parts agree.
:::

:::atom set.complex.addition | The cosine and the sine of a sum
For all angles $\alpha$ and $\beta$
$$\begin{aligned}\cos(\alpha+\beta)&=\cos\alpha\cos\beta-\sin\alpha\sin\beta,\\\sin(\alpha+\beta)&=\sin\alpha\cos\beta+\cos\alpha\sin\beta .\end{aligned}$$
For every whole number $n$ we have $(\cos\varphi+i\sin\varphi)^n=\cos n\varphi+i\sin n\varphi$.
:::

The minus sign, which one likes to put into the wrong line, comes from $i\cdot i=-1$. The formula with $n$ is the same thing many times: $n$ equal turns are one turn by the $n$-fold angle. It is called after de Moivre. For a negative $n$ one turns back. If $n\ge1$ and $z^n=1$, then $|z|=1$, and the formula, [read backwards](/read/dev.set.complex.roots.five-steps-home), finds all such numbers $z$.

:::pause
Find a formula for $\cos3\varphi$ that contains only $\cos\varphi$.
+++
Write $c=\cos\varphi$ and $s=\sin\varphi$. The real part of $(c+is)^3$ is $c^3-3cs^2$, because $i^2=-1$, and the terms with one or three factors $i$ are imaginary. With $s^2=1-c^2$ this gives $\cos3\varphi=4c^3-3c$. This little formula decides [why one cannot divide every angle into three with ruler and compass](/read/dev.fld.draw.required.out-of-reach).
:::

::drills formulas

## Turns about other points

Until now everything turned about $0$. To turn about another point $c$, leave $c$ where it is. For every other point $z$ look at the arrow from $c$ to $z$. It is $z-c$. Turn this arrow, and let it begin at $c$ again:
$$z\longmapsto c+u(z-c),\qquad|u|=1 .$$

Multiplied out, this is $uz+b$ with $b=c-uc$. So if $u\ne1$, each map $z\mapsto uz+b$ is a turn: its centre is the point that it leaves in its place, and $c=\frac b{1-u}$. If $u=1$, it is a shift by $b$.

With this the plane can be calculated. If one turns first about one point and then about another one, $z\mapsto u(vz+b)+d$, there is the factor $uv$ in front of $z$. So the angles add, wherever the centres are. If $uv\ne1$, the result is one turn about the point $\frac{ub+d}{1-uv}$. If $uv=1$, nothing is left of the turning and only a shift remains.

:::pause
A pirate's letter says: walk from the gallows $g$ to the oak $p$, turn right by a right angle, walk as far again, and put in a stake. Do the same with the pine $q$, but turn left. The treasure lies half way between the stakes. The gallows is gone. Write down both stakes as numbers and find the treasure.
+++
One arrives at the oak with the arrow $p-g$. Turned to the right it is $-i(p-g)$. So the stakes are at $p-i(p-g)$ and $q+i(q-g)$. Half way between them is
$$\frac{p+q}2+\frac{-ip+ig+iq-ig}2=\frac{p+q}2+i\,\frac{q-p}2 .$$
*The gallows has dropped out.* The treasure is reached from the middle between the trees by going half the way from the oak to the pine, turned to the left.
:::

The calculation is short, and it says *that* it is so. [Why it must be so](/read/dev.geo.triangle.turns.gallows-are-gone) is seen if one asks which turns follow each other here.

::drills centres

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- For $z,w\ne0$ the point $wz$ lies in the cross of $z$ and $iz$ as $w$ lies in the cross of $1$ and $i$. So multiplying by $w$ turns by the angle of $w$ and stretches by $|w|$.
- Angles are added, up to whole turns. Whoever wants an equality of angles must exclude the whole turns.
- With points on squared paper this is exact: the coordinates of the factors are whole numbers, and so are those of the product.
- The formulas for $\cos(\alpha+\beta)$ and $\sin(\alpha+\beta)$ are one product of two numbers of length $1$.
- $z\mapsto c+u(z-c)$ with $|u|=1$ is the turn about $c$.
:::

## Problems

::problem x.set.complex.machin

Machin used this in 1706 to calculate a hundred decimal places of $\pi$. The two angles are small, and a small angle can be calculated quickly from its tangent, here $\frac15$ and $\frac1{239}$.

:::write halfway proof | Half of an angle
1. Let $z$ be a number of length $1$ other than $-1$. Show that $1+z$ points in the direction that halves the angle between $1$ and $z$.
2. Let $p$ and $q$ be two different points of the circle round $0$ with the radius $1$, and let $r$ be a third point of it. How does $\left(\frac{q-r}{p-r}\right)^2$ depend on $r$?
3. Stand at a point $r$ of the circle and turn to the left from the direction of $p$ to that of $q$. What does the second part say about this angle?
+++ hint
For the first part let $z\ne1$, and look at the parallelogram with the corners $0,1,1+z,z$. For the second part use $\bar p=\frac1p$, and calculate $\frac w{\bar w}$ for $w=\frac{q-r}{p-r}$.
+++
1. For $z=1$ the angle is $0°$, and $1+z=2$ has the direction of $1$. Otherwise the sides $1$ and $z$ of the parallelogram are equally long. So it is a rhombus, and its diagonal halves the angle. By calculation, for every $z\ne-1$ of length $1$: $(1+z)^2=z\,(\bar z+2+z)$, and the bracket is $2+2x$, where $x$ is the real part of $z$. Since $x>-1$, this is a positive real number. So the square of $1+z$ has the direction of $z$. Take the angle of $z$ between $-180°$ and $180°$. Then $1+z$ has half of it, up to a half turn. This half lies between $-90°$ and $90°$, and the real part $1+x$ is positive, so there is no half turn.

2. Put $w=\frac{q-r}{p-r}$. For points of the circle $\bar p=\frac1p$, so
$$\bar w=\frac{\frac1q-\frac1r}{\frac1p-\frac1r}=\frac{(r-q)\,p}{(r-p)\,q}=\frac pq\,w .$$
Hence $\frac w{\bar w}=\frac qp$, and $w^2=\frac w{\bar w}\,w\bar w=\frac qp\,|w|^2$. So the *direction* of $w^2$ is that of $\frac qp$, whatever $r$ is. Only the length depends on $r$.

3. The angle of $w$ is the angle by which one turns to the left, at $r$, from the direction of $p$ to that of $q$. Twice this angle is the angle from $p$ to $q$ at the centre, up to whole turns. So the angle at $r$ is the same for all points $r$ of the circle, up to half turns: it is half the angle at the centre. So for $w$ there are only two directions, which are opposite to each other. The imaginary part of $w$ is positive if $q$ lies on the left for somebody who looks from $r$ to $p$, and negative if it lies on the right. This is different on the two sides of the chord. *So on each side of the chord the angle is always the same, and if $r$ passes to the other side, it jumps by a half turn.*
:::
