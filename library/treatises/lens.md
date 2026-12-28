---
title: Going nearer
question: What does one see from very near?
subject: Analysis
treatise: derivative
needs: >-
  You need to know [what a limit is](R:dev.ana.near.limits.distances-alone), and that [closed intervals, each inside the one before, have exactly one point in common if their lengths tend to $0$](R:dev.ana.near.nested.nowhere-to-meet). What a slope is, is explained. The logarithm and $e^x$ are used under "The bell".
---

A curve, and above it a lens. In the lens one sees a small piece of the curve, enlarged equally in both directions.

*Move the point along the curve, and go nearer.*

[[near|Nearer]] [[far|Farther]]

At first there are hills. Then there is one slope, a little bent. And then a straight line, wherever the point is.

From very far everything looks like a point, and from very near this curve looks like a line. A line through a given point is known by one number. So there is one number for each point of the curve. What are these numbers worth? Whoever looks through a lens sees only what is near. How does one come back from there to the whole?

## Straight
@ When does a curve have a slope?

Let the lens stand over the point with the abscissa $a$ and enlarge $M$ times. At the place $x$ in the lens one sees the point $a+\frac xM$ of the curve, and its height above the middle, enlarged:
$$M\left(f\left(a+\tfrac xM\right)-f(a)\right).$$
The curve is straight from very near if this comes as close as we like to $mx$, for one number $m$ and for all $x$ in the lens at once. Write $h$ for the small step $\frac xM$. Then this says
$$f(a+h)=f(a)+mh+r(h),\qquad\frac{r(h)}h\to0 .$$
For the difference to the line, seen in the lens, is $M\,r(h)$. This is $x\cdot\frac{r(h)}h$, and $x$ is never larger than the lens. Conversely, choose two places $d$ and $-d$ in the lens, with $d>0$. For a small step $h\ne0$ enlarge $\frac d{|h|}$ times. Then $h$ stands at one of the two, and the difference there has the size $d\cdot\left|\frac{r(h)}h\right|$. If it becomes small, $\frac{r(h)}h$ does too. At $h=0$ nothing is left over, $r(0)=0$.

We call $m$ the *slope* of $f$ at $a$, and write $f'(a)$. *It is not a quotient of nothing by nothing. It is the line that one sees.*

[[smooth|A smooth curve]] [[corner|A corner]] [[rough|A rough one]]

[[#corner]]Not every curve has slopes. A corner stays a corner in every lens.

[[#rough]]And there is a curve that is nowhere straight. Let $s(x)$ be the distance from $x$ to the nearest whole number, a row of tents. Add up smaller and smaller tents,
$$T(x)=s(x)+\frac{s(2x)}2+\frac{s(4x)}4+\dots$$
It has no gap, for what comes after the $n$-th term is never more than $2^{-n}$. Go nearer, and there are always new tents.

*$T$ has a slope at no point.* {takagi}

*Proof.* If a curve has the slope $m$ at $a$, then chords over smaller and smaller intervals that contain $a$ have slopes that tend to $m$. {chords} For let $u\le a\le v$ and $u<v$. The chord over $[u,v]$ has the slope $m$, up to an error of at most
$$\frac{|r(v-a)|+|r(u-a)|}{v-u},$$
and the two numbers $v-a$ and $a-u$ together make $v-u$. So if $|r(h)|\le\varepsilon|h|$ over the interval, the error is at most $\varepsilon$.

Now cut the line at the multiples of $2^{-n}$, and take the interval from the last of them that is not beyond $a$ to the next one. At its ends all tents after the first $n$ are $0$. Each of the first $n$ is straight over the interval, with the slope $1$ or $-1$. So the slope of the chord is a sum of $n$ numbers $\pm1$. For $n+1$ the interval is one half of this one. The $n$ numbers stay, and one more is added. A sequence that changes by $1$ at every step has no limit.

Teiji Takagi found this curve in 1903.

## One lens after another
@ What becomes of slopes when functions follow one another?

First $f$ sends $x$ to $y$, and then $g$ sends $y$ to $z$. The picture shows the three lines, with small equal steps about the point on the first. *Move the point.*

From near, $f$ does nothing but stretch the steps by a number $m$, its slope. Then $g$ stretches what it gets by its own slope $n$ at the place where one has arrived. So both together stretch by $mn$:
$$(g\circ f)'(a)=g'(f(a))\cdot f'(a) .$$

*Proof.* Let $b=f(a)$ and $k=f(a+h)-b=mh+r(h)$. Then
$$\begin{aligned}g(b+k)&=g(b)+nk+q(k)\\&=g(b)+nm\,h+\big(n\,r(h)+q(k)\big).\end{aligned}$$
Is the bracket small against $h$? The first term is. And for each $\varepsilon>0$ we have $|q(k)|\le\varepsilon|k|$ as soon as $k$ is small, also for $k=0$. But $|k|$ is at most $(|m|+1)|h|$ as soon as $h$ is small.

Whoever looks from near has only to multiply. If $g$ undoes $f$ and both have slopes, then $mn=1$, so the slope of the way back is $\frac1m$. And if $m=0$, the way back has no slope there. The cube root at $0$ is an example.

## From near to far
@ What does one know of the whole if one knows it near every point?

Suppose that a car never drives faster than $100$. Then after two hours it is at most $200$ away. Everybody believes this. But "faster" is said of single moments, which last no time, and "after two hours" of a whole way. What leads from one to the other?

Slopes have a sign here. A line that goes down to the right has a negative slope, and $-1$ is larger than $-2$.

*If $f$ has a slope at each point of $[u,v]$, and the chord over $[u,v]$ has the slope $s$, then somewhere the slope of $f$ is at least $s$, and somewhere it is at most $s$.* {steep}

[[#halve]]*Proof.* Cut the interval into halves. The slope of the chord is the mean of the slopes of the two half chords. So one of them has a slope at least as large as the whole.

[[halve|Halve]] [[whole|From the beginning]]

Take that half and halve it again, and go on. The intervals have one point $a$ in common. The chords over them all have slopes at least $s$, and we have seen that their slopes tend to $f'(a)$. So $f'(a)\ge s$. In the same way one finds a point with the slope at most $s$, if one always takes the half with the smaller slope.

**So if no slope is larger than $K$, no chord has a slope larger than $K$.** Halving is the bridge from near to far. It rests on the line without gaps: where the common point is missing, the bridge breaks.

What comes over this bridge at once:

*A function whose slope is $0$ everywhere on an interval is constant there.* {still} For each chord has the slope $0$.

*Two functions with the same slopes everywhere on an interval differ there by a constant.* For their difference has the slope $0$.

[[#area]]And this is worth very much. Let $f$ be continuous, and let $F(x)$ be the area between its curve and the axis from $u$ to $x$. What lies below the axis counts as negative, and if $x$ is to the left of $u$, the sign is reversed. Go on by a small step $h$. The area changes by a strip, as wide as $h$ and about as high as $f(x)$. For $h$ of either sign,
$$\frac{F(x+h)-F(x)}h$$
lies between the least and the greatest value of $f$ over the step, and both tend to $f(x)$. So
$$F'(x)=f(x) .$$
*The slope of the area is the height.* If somebody has any function $G$ with the slopes $f$, it differs from $F$ by a constant, and so the area from $u$ to $v$ is
$$G(v)-G(u) .$$ {area}
To measure a whole area it is enough to know two values of a function. The slopes of $\frac{x^3}3$ are $x^2$. So the area under the parabola from $0$ to $1$ is $\frac13$.

## Pretend
@ What if one takes the line for the curve?

We look for the number whose square is $2$, so for the place where $f(x)=x^2-2$ is $0$. For a curve this is difficult, and for a line it is easy. So pretend. Begin at $1$, put the line in the place of the curve, and go to where the line is $0$.

[[#newton]]The slope at $x$ is $2x$, so from $x$ one comes to
$$x-\frac{x^2-2}{2x}=\frac12\left(x+\frac2x\right).$$

[[step|Once more]] [[again|From 1]]

From $1$ one gets $\frac32$, then $\frac{17}{12}$, then $\frac{577}{408}$. *The number of correct digits doubles at each step*, roughly. Why so fast? Calculate how far the new number is from $\sqrt2$:
$$\frac12\left(x+\frac2x\right)-\sqrt2=\frac{(x-\sqrt2)^2}{2x} .$$ {newton}
If the error was a thousandth, it is less than a millionth now. The lens says why. Seen from near, a curve and its line differ by something that is small even against the step. We shall see now how small.

## When the line is gone
@ What does one see at the top of a hill?

If a curve has a slope at the top of a hill, the line there is level, and the lens shows nothing. So take the line away and use another lens. It enlarges $M$ times across and $M^2$ times upwards.

[[#parabola]]*Move the point.* A line was all that the first lens could show. The second one shows the parabola $\frac c2x^2$, where $c$ is the slope of the slope. At a few places $c=0$, and it is a level line there.

*Let $f$ have a slope at each point near $a$, and let $f'$ have the slope $c$ at $a$. Then*
$$f(a+h)=f(a)+f'(a)\,h+\tfrac c2h^2+r(h),$$
*and $\frac{r(h)}{h^2}$ tends to $0$.* {second}

*Proof.* The remainder $r$ is a function of $h$, and $r(0)=0$. Its slope at $h$ is $f'(a+h)-f'(a)-ch$. That $f'$ has the slope $c$ at $a$ says just this: for each $\varepsilon>0$ we have $|r'(h)|\le\varepsilon|h|$ as soon as $h$ is small enough. Now go over the bridge. Between $0$ and $h$ no slope of $r$ is larger than $\varepsilon|h|$ in size. We use this for $r$ and for $-r$ and get $|r(h)|\le\varepsilon|h|\cdot|h|$.

So *all hilltops where $c$ is not $0$ are alike*. They differ only in how narrow the parabola is. If $c<0$ and $f'(a)=0$, the point $a$ is higher than all others near it.

And now the doubling is clear. The curve and its line differ by about $\frac c2h^2$. Whoever takes one for the other makes an error of the size of the square of the step, or a smaller one if $c=0$. This error in height is then divided by the slope $2x$, and near $\sqrt2$ the slope is not small. That is needed. If one looks for the zero of $x^2$ in the same way, where the slope is $0$ too, one comes from $x$ only to $\frac x2$.

## The bell
@ What becomes of a hill that is multiplied by itself?

Let $f$ be a positive function with a top of height $1$ at the place $a$, and let its second slope there be $-c$, with $c>0$. Multiply $f$ by itself, $n$ times. At the top it is still $1$. Close beside it, a number below $1$ is multiplied by itself and dies out. [[#bell]]Near $a$ the hill becomes a needle.

[[power|Twice as many factors]] [[first|Only one factor]]

But follow it with a lens that enlarges $\sqrt n$ times across. In the lens the needle stands still, and it has a shape. For each $x$

$$f\left(a+\tfrac x{\sqrt n}\right)^n\;\to\;e^{-\frac c2x^2}.$$ {bell}

*Proof.* At the top there is a parabola, $f(a+h)=1-\frac c2h^2+r(h)$. The logarithm has the slope $1$ at $1$, so $\log f(a+h)=-\frac c2h^2+\varrho(h)$, and $\varrho(h)$ is small against $h^2$. Put $h=\frac x{\sqrt n}$ and multiply by $n$. The first term becomes $-\frac c2x^2$, whatever $n$ is, and the second tends to $0$.

**Which hill it was has been forgotten.** Only $c$ is left. That is one reason why the bell stands in so many places: it is what remains of any hill of this kind when many equal factors come together.

One of them is hidden in $n!$, for this is the area under $t^ne^{-t}$ from $0$ on. (The slope of $t^ne^{-t}$ is $nt^{n-1}e^{-t}-t^ne^{-t}$, and for $n\ge1$ the function $t^ne^{-t}$ is $0$ at the beginning and tends to $0$ far away. So the area for $n$ is $n$ times the area for $n-1$, and for $0$ it is $1$.) The top is at $t=n$. Measure across in units of $n$, so $t=ns$. Then the function is $\left(\frac ne\right)^n$ times the $n$-th power of $s\,e^{1-s}$, a hill with the top at $1$ and with $c=1$. In the lens, $t=n+\sqrt n\,x$, so
$$n!=\sqrt n\left(\frac ne\right)^n\cdot A_n,$$
where $A_n$ is the area under the curve in the lens. It begins at $x=-\sqrt n$, where $t=0$, and we let it be $0$ to the left of that. This curve tends to $e^{-x^2/2}$ at each $x$. The areas tend to the area under the bell too. For that it is not enough that the curves do. But all of them lie below one curve with a finite area, $e^{-x^2/2}$ on the left of $0$ and $e^{-x^2/(2+2x)}$ on the right, and [that is enough](/atom/ana.measure.dominated). [The area under the bell](R:dev.ana.integral.gaussian.under-the-bell) $e^{-x^2/2}$ is $\sqrt{2\pi}$. So
$$n!\approx\sqrt{2\pi n}\left(\frac ne\right)^n .$$ {stirling}
For $n=10$ this gives $3598696$, and $10!$ is $3628800$. There is [another way to it](R:dev.ana.series.stirling.pack-of-cards), with a pack of cards.

## In the plane
@ What takes the place of the slope?

A map of the plane gives each point an image. It bends the net of lines on the left into the one on the right. And below there are two lenses, one over the point and one over its image.

[[turn|Squaring]] [[wave|A wave]] [[fold|A fold]]

[[#plane]]*Move the point on the left.* However the net is bent in these three, from very near the squares become parallelograms, all of the same kind, and at some places they are pressed flat. We ask the same as before:
$$f(a+h)=f(a)+Ah+r(h),\qquad\frac{|r(h)|}{|h|}\to0 .$$
Now $h$ is a small arrow, and $A$ is a linear map. It has a table of four numbers. *The slope was the smallest case of this, a table with one number.*

What we knew stays true. If one map follows another, the linear maps follow one another, so the tables are multiplied, and the proof is the same word for word. And there is something new to read off: the parallelogram in the lens has $|\det A|$ times the area of the square. The sign of the determinant says whether it has been turned over. This is [how an area begins to change](R:dev.ana.linearise.determinant.percents-add).

Take the map that squares a complex number $z=x+iy$. Because $(z+h)^2=z^2+2zh+h^2$, its linear map is multiplication by $2z$. So for $z\ne0$ the squares in the lens are only turned, and stretched $2|z|$ times, and they stay squares. At $z=0$ the linear map is $0$, and it presses them into a point. There one needs the second lens again, and it shows the squaring itself. It takes $h$ to $h^2$. The angle through which one turns from the axis on the right to $h$ is doubled, where full turns do not count.

In this fold the determinant is $0$ along a whole line. The squares are pressed flat there, and beyond it the net comes back on itself. Where the determinant is not $0$ and the linear map changes continuously with the point, the map can be undone near the point. This is [the inverse function theorem](/atom/ana.contract.inverse-function).

## What no lens shows
@ Is a function known by all its lenses at one point?

A lens for lines, a lens for parabolas, and one may go on, to $M^3$, to $M^4$ and so on. Perhaps with all of them at a single point one knows the whole function?

[[#flat]]Here is $e^{-1/x^2}$, with the value $0$ at $x=0$. Stand at $0$. The lens shows a level line. Enlarge the height $M^2$ times, $M^5$ times, $M^{100}$ times: it comes as close as you like to a level line, if only $M$ is large. For at the place $x\ne0$ in the lens one sees
$$M^k\,e^{-M^2/x^2},$$
and an exponential beats every power. It does so for all $x$ in the lens at once, for the value is largest at the edge. {flat} *Every lens at $0$ says that there is nothing. And yet the function is $0$ nowhere else.*

So one point is not enough, however closely one looks. What one sees from near, where there is something to see, is a small and simple thing, a number, a parabola, a table. To know the whole on an interval, the slopes at all its points and one height are enough, and it is the halving that leads from one point to the next. The lens makes things easy, and the line without gaps makes them add up.

::inquiries
