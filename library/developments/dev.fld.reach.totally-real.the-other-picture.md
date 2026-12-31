---
id: dev.fld.reach.totally-real.the-other-picture
title: Can a stick of length one replace the compass?
status: draft
commission: the reading "can-stick-replace-compass" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.fld.reach.totally-real.the-other-picture/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.embeddings.extend, capability: apply}
  - {atom: geo.constructions.coordinates, capability: apply}
  - {atom: fld.draw.criterion, capability: recall}
---

Take a stick of length $1$ in the place of the compass. One lays it on a drawn line, with one end at a mark, and then one may mark the other end. Besides there is a ruler without marks, and all points with rational coordinates are marked already.

The stick is stronger than it looks. Lay it on the line through $(0,0)$ and $(1,1)$. Its end is at $\left(\frac1{\sqrt2},\frac1{\sqrt2}\right)$. So here is $\sqrt2$.

And now a task. [Draw the unit circle and the vertical line at $\sqrt2-1$][^task]. They meet at the heights $\pm0.910\ldots$ A compass finds these points at once. Can the stick find them too?

[^task]: ![task]
  The unit circle and the line $x=\sqrt2-1\approx0.414$. Can one find the two points with a ruler and a stick of length $1$?

:::write guess line
Guess: can the stick find the points? Give a reason for your guess, even if it is a weak one.
:::

## A reason that sounds good

"The stick is a compass. If one end is held fast, the other end runs on a circle of radius $1$."

:::pause no
Does this settle the question?
+++
No. The stick has to lie on a line that is *already drawn*, and this line goes through the mark at which one end is held. So one meets the unit circle only with lines *through its centre*. The line $x=\sqrt2-1$ does not go through the centre. Perhaps there is another way to these points. But this one does not lead there.
:::

Let us see what the stick can do. If $A$ and $B$ are two different marks and $B-A=(a,b)$, then the line $AB$ has the direction $(a,b)$ and this vector has the length $\sqrt{a^2+b^2}$. So the stick marks

$$A\pm\frac1{\sqrt{a^2+b^2}}\,(a,b).$$

The ruler can calculate with the coordinates of the marks, since [enough points are given][^ruler]. So together they give the four operations and one new thing: with $a$ and $b$ [they find][^length] $\sqrt{a^2+b^2}$.

[^length]: Let $r=\sqrt{a^2+b^2}$. If $a\ne0$, lay the stick from $(0,0)$ towards $(a,b)$. The first coordinate of its end is $\frac ar$, and $r=a:\frac ar$. If $a=0$, then $r=|b|$.

[^ruler]: With $(0,0)$, $(\pm1,0)$ and $(0,\pm1)$ a ruler can add, multiply and divide, if it may choose free points in given regions. Here one takes a rational point each time, for every region contains one, and it is marked already. [What can a ruler do alone?](/read/dev.geo.constructions.ruler-only.what-the-coin-knows)

So one gets $\sqrt2=\sqrt{1^2+1^2}$, then $\sqrt3=\sqrt{1^2+(\sqrt2)^2}$, then $\sqrt5=\sqrt{1^2+2^2}$, and in this way the square root of every whole number.

:::pause
We need $\sqrt{1-(\sqrt2-1)^2}=\sqrt{2\sqrt2-2}$ for the height. Can you write $2\sqrt2-2$ as a sum of two squares of numbers that one has already? Try for a minute.
+++
It does not work. But why? $2\sqrt2-2=0.828\ldots$ is positive, and with real numbers it is certainly a sum of two squares. That one does not succeed proves nothing. So we need an idea.
:::

## The other picture

Do the whole thing once more, with one change: write $-\sqrt2$ wherever $\sqrt2$ stood. The number $\sqrt2$ came from the equation $x^2=2$. The number $-\sqrt2$ satisfies it as well. [No equation with rational coefficients][^twins] can tell them apart.

[^twins]: If $p+q\sqrt2=0$ with rational $p,q$, then $p=q=0$. So each true equation that is built from $\sqrt2$ and rational numbers with the four operations stays true for $-\sqrt2$. [Why is there no preferred square root of minus one?](/read/dev.fld.embeddings.splitting-unique.no-preferred-root)

In the other picture, the line stands at $-\sqrt2-1\approx-2.414$. And there it [misses the circle][^missed].

[^missed]: ![twins]
  On the left the line at $\sqrt2-1$, on the right the line at $-\sqrt2-1$. The equations are the same up to the sign of $\sqrt2$.

::live fld-draw/twins

Now watch the stick in both pictures at once. We follow three moves.

| Move | In the first picture | In the other picture |
|---|---|---|
| Stick on the line through $(0,0)$ and $(1,1)$ | $\left(\frac{\sqrt2}2,\frac{\sqrt2}2\right)$ | $\left(-\frac{\sqrt2}2,-\frac{\sqrt2}2\right)$ |
| Ruler: calculate $\sqrt2-1$ | $0.414\ldots$ | $-2.414\ldots$ |
| Stick from $(0,0)$ towards $(1,\sqrt2-1)$ | divide by $\sqrt{1+(\sqrt2-1)^2}=1.082\ldots$ | divide by $\sqrt{1+(\sqrt2+1)^2}=2.613\ldots$ |

In the first line the stick lies the other way round in the other picture. That does not matter, as one may lay it in both directions.

:::pause
Every move works in both pictures. Why must this be so for the stick, whatever one has drawn before?
+++
The stick needs the root of $a^2+b^2$. In the other picture, $a$ and $b$ have become *real* numbers $a'$ and $b'$. Each of them may be the old number or a new one: a rational number stays as it is. They are not both $0$, because $a$ and $b$ are not both $0$ and only $0$ becomes $0$. So $a'^2+b'^2$ is positive. Its root is real, and one can divide by it. In the other picture the end of the stick has real coordinates again. It may lie in the opposite direction. The stick never asks for the root of a negative number, in neither picture.
:::

The compass however asks for $\sqrt{2\sqrt2-2}$. In the first picture this is the root of $0.828\ldots$, and in the other one the root of $-2\sqrt2-2=-4.828\ldots$ So the compass uses that $\sqrt2$ is the *positive* root. The stick is blind to this.

This is the proof, up to one point. We must say exactly what "the other picture" is, also if many roots have been taken.

## Every picture at once

Let $K$ be a field of real numbers of finite degree over $\mathbb{Q}$. A *picture* of $K$ is a map $\sigma\colon K\to\mathbb{C}$ that respects sums and products and is not $0$. We call it an embedding. It leaves the rational numbers in their places, and each number goes to [a root of its own minimal polynomial][^conjugates]. The field $\mathbb{Q}(\sqrt2)$ has two pictures.

[^conjugates]: And every root occurs: for each root $z'$ of the minimal polynomial of $z\in K$ there is a picture of $K$ that shows $z$ as $z'$. [In how many ways does a field embed?](/read/dev.fld.embeddings.count.consistent-choices)

Some fields have a picture in which non-real numbers occur. For $K=\mathbb{Q}(\sqrt[3]2)$ there is one that sends $\sqrt[3]2$ to a complex cube root. We are interested in the numbers to which this never happens.

:::pause
Which of these numbers have only real roots in their minimal polynomials: $\sqrt2$, $\sqrt[3]2$, $\sqrt[4]2$, $2\cos\frac{360°}7$?
+++
$\sqrt2$, with $\pm\sqrt2$. And $2\cos\frac{360°}7$, whose minimal polynomial $X^3+X^2-2X-1$ has the roots $2\cos\frac{k\cdot360°}7$ for $k=1,2,3$. But not $\sqrt[3]2$, and not $\sqrt[4]2$: the polynomial $X^4-2$ also has the roots $\pm i\sqrt[4]2$.

Are these really the minimal polynomials? $X^2-2$, $X^3-2$ and $X^4-2$ are irreducible by Eisenstein's criterion with the prime $2$. For the cosine let $\zeta\ne1$ be a complex number with $\zeta^7=1$, and $t=\zeta+\zeta^{-1}$. Divide $1+\zeta+\dots+\zeta^6=0$ by $\zeta^3$. This gives $t^3+t^2-2t-1=0$. The only possible rational roots $\pm1$ do not fit, so this polynomial of degree $3$ is irreducible.
:::

:::atom fld.reach.totally-real | What the stick cannot leave
A real number is called *totally real* if it satisfies a rational equation other than $0=0$ and all complex roots of its minimal polynomial over $\mathbb{Q}$ are real.

(a) The totally real numbers form a field. With $a$ and $b$ it also contains $\sqrt{a^2+b^2}$.

(b) Every point that can be found with ruler and stick has totally real coordinates.

(c) The common points of the line $x=\sqrt2-1$ and the unit circle can be found with ruler and compass, but not with ruler and stick.
:::

Part (a) would be hard with polynomials: who can see from two polynomials with real roots that the one for the sum has only real roots? With pictures it is easy. Let $a$ and $b$ be totally real and $K=\mathbb{Q}(a,b)$. A picture $\sigma$ of $K$ sends $a$ and $b$ to real numbers. Everything else in $K$ is calculated from $a$ and $b$ with the four operations, so $\sigma$ sends *all* of $K$ to real numbers. So the images of $a+b$ and $ab$ are real too, in every picture. And these images are [all the roots][^all] of their minimal polynomials.

[^all]: Here one uses that a picture of the small field $\mathbb{Q}(c)$ can be continued to a picture of $K$. So no root is forgotten. [Embeddings extend](/atom/fld.embeddings.extend)

:::pause no
"And with $a$ also $\sqrt a$ is totally real, if $a>0$. For one can take the root in each picture." Is that right?
+++
No. In some pictures $a$ may become negative. For $a=2\sqrt2-2$ this happens. What one may use is not $a>0$, but that $\sigma(a)\ge0$ in *all* pictures. For a sum of two squares $a^2+b^2$ this is true, since $\sigma(a^2+b^2)=\sigma(a)^2+\sigma(b)^2$ and both squares are squares of real numbers.
:::

Part (b) follows by looking at the moves. At the beginning there are rational coordinates. The ruler uses the four operations, and the stick divides by $\sqrt{a^2+b^2}$. By (a) one never leaves the field of the totally real numbers.

And for (c) the height $y=\sqrt{2\sqrt2-2}$ remains. In a picture of $\mathbb{Q}(y)$ with $\sqrt2\mapsto-\sqrt2$, the number $y^2$ goes to $-2\sqrt2-2<0$. So $y$ goes to a number that is not real.

::drills pictures

## No degree shows it

What is remarkable here is that all the older tests are silent. The number $y=\sqrt{2\sqrt2-2}$ has degree $4$, and the field of all its conjugates has [the degree $8$][^eight]. Each step towards it is a square root. The *kind* of equation is not the obstacle. It is the sign, in a picture that one does not see.

[^eight]: The number $\sqrt2=1+\frac{y^2}2$ lies in $\mathbb{Q}(y)$. If $y$ were in $\mathbb{Q}(\sqrt2)$, the other picture of this field would send $y$ to a real number with the square $-2\sqrt2-2$, and there is none. So $y$ has degree $2$ over $\mathbb{Q}(\sqrt2)$ and degree $4$ over $\mathbb{Q}$. Its minimal polynomial is $(X^2+2)^2-8$, with the roots $\pm\sqrt{2\sqrt2-2}$ and $\pm i\sqrt{2\sqrt2+2}$. The real field $\mathbb{Q}(y)$ does not contain the last two. The product $\sqrt{2\sqrt2-2}\cdot i\sqrt{2\sqrt2+2}$ is $2i$. So with $i$ one has all four, and the degree is $8$.

And what does the stick reach? More than one expects. For example the regular pentagon.

:::pause yes
For the pentagon one needs the corner $(\cos72°,\sin72°)$. For $\zeta=\cos72°+i\sin72°$ divide $1+\zeta+\dots+\zeta^4=0$ by $\zeta^2$: the number $t=\zeta+\zeta^{-1}=2\cos72°$ satisfies $t^2+t-1=0$. As it is positive, $\cos72°=\frac{\sqrt5-1}4$. And $4\sin^272°=4-t^2=3+t=\frac{5+\sqrt5}2$. Is this number positive in every picture? Then look for a way with the stick: the hypotenuse for the legs $2$ and $\sqrt5+1$ helps.
+++
In the other picture it is $\frac{5-\sqrt5}2>0$, so there is no obstacle. We have $2^2+(\sqrt5+1)^2=10+2\sqrt5=4\cdot\frac{5+\sqrt5}2$. So the stick finds $\sqrt{10+2\sqrt5}$, and this is $4\sin72°$. It also finds $\sqrt5$, and so $\cos72°$. The other corners are the powers of $\zeta$, and their coordinates come from these two numbers with the four operations.
:::

A theorem of Hilbert says that this is no accident. The stick finds *every* totally real number that ruler and compass find. We only report this. The proof needs a theorem about sums of squares: a number that is positive in every picture is a sum of squares.

So among the numbers that ruler and compass find, the stick misses exactly those that are real for us, but not in every picture. A field of real numbers that contains with $a$ and $b$ also $\sqrt{a^2+b^2}$ is called *Pythagorean*. The stick finds the smallest one.

::drills stick

:::recall guess
This was your guess about the two points. If you were wrong, which reason has misled you?
:::

:::write whole-proof proof | The stick stays real, with nothing in front of you
Prove that the point $\left(\sqrt2-1,\sqrt{2\sqrt2-2}\right)$ cannot be found with ruler and stick, if all points with rational coordinates are marked at the beginning. You may use: if $L$ is a field of finite degree over a field $K\subseteq L$, then each embedding of $K$ into $\mathbb{C}$ can be continued to an embedding of $L$.
+++ hint
Suppose that the point is found, and consider the field $L$ that the coordinates of all marks of this drawing generate. Take an embedding of $L$ with $\sqrt2\mapsto-\sqrt2$.
+++ hint
Go through the moves in their order, and show that the images of all coordinates are real.
+++
Suppose that the point is found after finitely many moves. Let $L$ be the field that the coordinates of all marks used and $\sqrt2$ generate. They are found by finitely many operations and square roots, so $L$ has finite degree over $\mathbb{Q}$. The map $u+v\sqrt2\mapsto u-v\sqrt2$ is an embedding of $\mathbb{Q}(\sqrt2)$. Continue it to an embedding $\sigma\colon L\to\mathbb{C}$.

*All coordinates of marks have real images.* For the rational points at the beginning this is clear. Suppose that it holds for the marks before a move. If the move marks the common point of two lines through marks, its coordinates are calculated from the earlier ones with the four operations, so their images are real. If the stick is laid from $A$ along the line through $A$ and $B$, where $A\ne B$, let $B-A=(a,b)$ and $r=\sqrt{a^2+b^2}$. If $a\ne0$, the new mark is $A\pm\left(\frac ar,\frac br\right)$, and $r=a\cdot\left(\frac ar\right)^{-1}\in L$; if $a=0$, then $r=|b|\in L$. We have $\sigma(r)^2=\sigma(a)^2+\sigma(b)^2$. The numbers $\sigma(a)$ and $\sigma(b)$ are real, so the right side is not negative, and $\sigma(r)$ is real. It is not $0$, since $r\ne0$ and $\sigma$ is injective. So the images $\sigma(A)\pm\left(\frac{\sigma(a)}{\sigma(r)},\frac{\sigma(b)}{\sigma(r)}\right)$ of the new coordinates are real.

But $y=\sqrt{2\sqrt2-2}$ is a coordinate of the point that we suppose to be found, and $\sigma(y)^2=\sigma(2\sqrt2-2)=-2\sqrt2-2<0$. So $\sigma(y)$ is not real. This is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The stick meets its circle only with lines through the centre. So it takes roots of sums of two squares, and no others.
- Every calculation with $\sqrt2$ and the four operations is at the same time a calculation with $-\sqrt2$. A move of the stick also works in both pictures. Only its direction may be the opposite one.
- A sum of two squares of totally real numbers is not negative in any picture. That is why the stick stays among the totally real numbers.
- The degree does not see this difference. A sign in another picture does.
- To compare two tools, look for a property that the moves of the one keep and those of the other do not.
:::

## Problems

::problem x.fld.reach.stick-roots

:::write long-stick proof | A stick of another length
(a) A stick has the length $\ell>0$, where $\ell$ is a rational number. Show that it finds the same points as the stick of length $1$, if all rational points are marked.

(b) Show the same for $\ell=\sqrt2$.

(c) A stick of length $\ell=\sqrt[4]2$ finds a number that the stick of length $1$ does not find. Which one?
+++ hint
What does a stick of length $\ell$ mark on the line through $A$ and $B$? Compare with the stick of length $1$ and the calculations of the ruler.
+++
With a stick of length $\ell$ one marks $A\pm\frac\ell r(a,b)$, where $A\ne B$, $(a,b)=B-A$ and $r=\sqrt{a^2+b^2}$. On the horizontal axis one marks $(\ell,0)$ from $(0,0)$. The ruler can calculate, since enough rational points are marked.

(a) Let $\ell$ be rational. From $\frac\ell r a$ and $\frac\ell r b$ one gets $\frac ar$ and $\frac br$ by dividing by $\ell$, and conversely. So each stick finds what the other one finds.

(b) The stick of length $1$ finds $\sqrt2$. So by (a)'s calculation it finds everything that the stick of length $\sqrt2$ finds. Conversely the stick of length $\sqrt2$ finds the number $\ell=\sqrt2$ on the axis. So one can divide by it and get what the stick of length $1$ marks.

(c) The number $\sqrt[4]2$ itself, on the axis. It is not totally real, since $X^4-2$ is irreducible and has the root $i\sqrt[4]2$.
:::

:::write signs proof | Which square roots does the stick find?
Let $m$ and $n$ be rational numbers such that $a=m+n\sqrt2>0$.

(a) Show: if $m-n\sqrt2<0$, the stick does not find $\sqrt a$.

(b) Show that the stick finds $\sqrt{k}$ for each rational number $k>0$.

(c) Find $\sqrt{4+2\sqrt2}$ with the stick, and $\sqrt{2+\sqrt2}$ as well. What about $\sqrt{3+\sqrt2}$?
+++ hint
In (b), begin with whole numbers. In (c), try $1^2+(1+\sqrt2)^2$, and write $3+\sqrt2$ as a sum of squares with a rational part left over.
+++
(a) If $a$ is rational, both numbers are equal, and the case does not occur. So let $n\ne0$. The embedding $\sqrt2\mapsto-\sqrt2$ of $\mathbb{Q}(\sqrt2)$ can be continued to $\mathbb{Q}(\sqrt2,\sqrt a)$, and there $\sigma(\sqrt a)^2=m-n\sqrt2<0$. So $\sqrt a$ has a conjugate that is not real, and it is not totally real.

(b) From $\sqrt{k+1}=\sqrt{(\sqrt k)^2+1^2}$ one gets the roots of all whole numbers one after the other. And $\sqrt{\frac kl}=\frac{\sqrt{kl}}l$.

(c) $1^2+(1+\sqrt2)^2=4+2\sqrt2$. So the stick finds $\sqrt{4+2\sqrt2}$. As $4+2\sqrt2=2(2+\sqrt2)$, one divides by $\sqrt2$ and gets $\sqrt{2+\sqrt2}$. For the last number $\left(1+\frac{\sqrt2}2\right)^2=\frac32+\sqrt2$, so $3+\sqrt2=\left(1+\frac{\sqrt2}2\right)^2+\left(\sqrt{\frac32}\right)^2$. By (b) the stick finds $\sqrt{\frac32}$. So it finds $\sqrt{3+\sqrt2}$ too.
:::
