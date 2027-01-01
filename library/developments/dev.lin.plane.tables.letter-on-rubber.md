---
id: dev.lin.plane.tables.letter-on-rubber
title: What does a table of four numbers do to the plane?
status: draft
commission: the reading "what-table-do-to-plane" of the inquiry "tables" in docs/proposals/levels
mathematics: dev.lin.plane.tables.letter-on-rubber/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
---

The letter F is printed on a sheet of rubber, and with it a grid of squares. The sheet is pinned down at the lower end of the F. Then somebody pulls it evenly, so that the squares become equal parallelograms.

You are told only two things. The arrow $(1,0)$, one square to the right, has gone to $(2,1)$. The arrow $(0,1)$, one square up, has gone to $(-1,1)$.

:::write guess line
The tip of the F was at $(2,3)$. Where is it now? Guess first, and then find a way to be sure.
:::

:::figure letter
Before and after. One square of the grid is shaded, and so is what has become of it.
:::

## Two arrows are enough

To get from the pin to the tip one went two squares to the right and three squares up. The grid was pulled along with the letter. So one now goes two *new* sides in the one direction and three new sides in the other:
$$2\cdot(2,1)+3\cdot(-1,1)=(1,5).$$

:::recall guess
The tip is at $(1,5)$. Nobody had to look at the F for this.
:::

The same works for every point, also between the crossings of the grid. The point $(x,y)$ is $x$ times the one arrow and $y$ times the other, so it goes to
$$x\cdot(2,1)+y\cdot(-1,1).$$

What have we used? The word "evenly". Said exactly, it means two things: the sum of two arrows goes to the sum of their images, and a multiple of an arrow goes to the same multiple of its image. A map that does this is called *linear*.

:::pause
[Another sheet][^bend] is moved by the rule $(x,y)\mapsto(x,\;y+x^2)$. Here $(1,0)$ goes to $(1,1)$, and $(0,1)$ stays. Where would $(2,0)$ go if two arrows were enough? Where does it go?
+++
It would go to twice $(1,1)$, so to $(2,2)$. In fact it goes to $(2,4)$. This map bends the level lines into parabolas. It was not pulled evenly, and two arrows tell nothing about the rest.
:::

[^bend]: ![bend]
  The rule $(x,y)\mapsto(x,y+x^2)$ bends the grid. From two arrows nobody could know this.

## Four numbers

So an even pull is known from two arrows, and two arrows are four numbers. One writes the arrows as columns beside each other:
$$\begin{pmatrix}2&-1\\1&1\end{pmatrix}.$$

*This is all that a matrix is: a list of where the arrows of the grid go.* The rule by which it acts on a point need not be learnt. Take $x$ times the first column and $y$ times the second.

:::atom lin.plane.tables | A table moves the plane
A table of four real numbers, also called a *matrix* with two rows and two columns, moves the points of the plane by the rule
$$\begin{pmatrix}a&b\\c&d\end{pmatrix}\begin{pmatrix}x\\y\end{pmatrix}=x\begin{pmatrix}a\\c\end{pmatrix}+y\begin{pmatrix}b\\d\end{pmatrix}=\begin{pmatrix}ax+by\\cx+dy\end{pmatrix}.$$
So its first column is the image of the arrow $(1,0)$, and its second column is the image of $(0,1)$. Let $T$ be the map that belongs to a table.

(a) $T(p+q)=T(p)+T(q)$ and $T(tp)=t\,T(p)$ for all arrows $p,q$ and all real numbers $t$. A map with these two properties is called *linear*.

(b) Every linear map of the plane into itself belongs to exactly one table.

(c) $T$ carries every straight line to a straight line or to a point. If the images of $(1,0)$ and $(0,1)$ do not lie on one line through $0$, it carries the squares of the usual grid to equal parallelograms that cover the plane.

*Some tables*

| the map | the table |
|---|---|
| turn by the angle $\varphi$ to the left | $\begin{pmatrix}\cos\varphi&-\sin\varphi\\\sin\varphi&\cos\varphi\end{pmatrix}$ |
| mirror that exchanges left and right | $\begin{pmatrix}-1&0\\0&1\end{pmatrix}$ |
| stretching by $s$ to the side and by $t$ upwards | $\begin{pmatrix}s&0\\0&t\end{pmatrix}$ |
| slide to the side, by $t$ times the height | $\begin{pmatrix}1&t\\0&1\end{pmatrix}$ |
| multiplying the complex number $x+iy$ by $a+bi$ | $\begin{pmatrix}a&-b\\b&a\end{pmatrix}$ |
:::

:::pause
Take the last row of the list. Why does multiplying by $a+bi$ have this table, with the same two numbers twice and one minus sign?
+++
Ask where the two arrows go. The arrow $(1,0)$ is the number $1$, and it goes to $a+bi$, so to $(a,b)$. The arrow $(0,1)$ is the number $i$, and it goes to $(a+bi)\,i=-b+ai$, so to $(-b,a)$.

The second column is the first one after a quarter turn. So [these special tables](/read/dev.set.complex.field.two-quarter-turns) turn the plane and stretch it by the same factor in all directions, and two numbers are enough for them.
:::

::drills read-the-columns

Now pull yourself.

::live lin-plane/rubber

## How much larger?

In the figure the shaded square had the area $1$. Which area has the parallelogram with the sides $(2,1)$ and $(-1,1)$?

One could measure a side and a height. There is a better way: *change the parallelogram until its area can be seen.* If one side slides along its own line, the parallelogram keeps its base and [its height][^slide]. So it keeps its area.

[^slide]: ![slide]
  The same base, the same height, the same area. Here the upper side slides until the other side stands upright.

Add half of $(2,1)$ to $(-1,1)$. This slides the second side to $(0,\frac32)$. Now slide the first side straight down, by a multiple of $(0,\frac32)$, until it is $(2,0)$. A rectangle stands there, with the sides $2$ and $\frac32$. The area is $3$.

:::write area proof | The area of a slanted square
Do the same with letters. Let $p=(a,c)$ with $a\ne0$, and $q=(b,d)$. Show that the parallelogram with the sides $p$ and $q$ has the area $|ad-bc|$.
+++ hint
Which multiple of $p$ must be added to $q$ so that its first coordinate becomes $0$?
+++
Add $-\frac ba\,p$ to $q$. Then $q$ becomes $\left(0,\;d-\frac{bc}a\right)$, and the area has not changed.

If $d-\frac{bc}a$ is not $0$, a multiple of this upright arrow added to $p$ turns $p$ into $(a,0)$. Again the area has not changed. Now it is a rectangle with the sides $|a|$ and $\left|d-\frac{bc}a\right|$, and their product is $|ad-bc|$.

If $d-\frac{bc}a=0$, then $q$ was a multiple of $p$. The parallelogram is flat, and its area is $0=|ad-bc|$.
:::

Every square of the grid is enlarged by this factor. So is every triangle, and every polygon, because it can be cut into triangles. A curved figure lies between polygons that are nearly as large as it is, so it has no choice either. A circle with the area $\pi$ becomes an ellipse with the area $|ad-bc|\,\pi$.

## What the sign says

In $|ad-bc|$ there are two bars. What do they throw away?

:::pause
Calculate $ad-bc$ for the quarter turn to the left and for the mirror that exchanges left and right. What has happened to the F in each case?
+++
The quarter turn has the table with the columns $(0,1)$ and $(-1,0)$, so $ad-bc=0\cdot0-(-1)\cdot1=1$. The mirror has the columns $(-1,0)$ and $(0,1)$, so the number is $-1$.

Both keep all areas. But the turned F can be turned back on the table, and the mirrored one cannot. One would have to lift the sheet and lay it on its face.
:::

*The sign says if the plane was turned over.* This is why the letter is an F. An A would look the same in a mirror, and you would not notice anything.

:::atom lin.plane.area | The factor for areas
Let $T$ be the map of the table $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ with real entries. The number $ad-bc$ is called the *determinant* of the table.

(a) $T$ multiplies the area of every polygon by $|ad-bc|$. In particular the unit square goes to a parallelogram with the area $|ad-bc|$, which is flat if this number is $0$.

(b) If $ad-bc\ne0$, then $T$ can be undone, by the table
$$\frac1{ad-bc}\begin{pmatrix}d&-b\\-c&a\end{pmatrix}.$$
If $ad-bc=0$, then all images lie on one line through $0$, some arrow other than $0$ goes to $0$, and $T$ cannot be undone.

(c) Let $ad-bc\ne0$. The shorter turn from the direction of $T(1,0)$ to that of $T(0,1)$ goes to the left if $ad-bc>0$, and to the right if $ad-bc<0$.
:::

One can see (c) without calculating. Pull the two arrows slowly. The number $ad-bc$ changes slowly too. To become negative it must pass through $0$, and there the sheet is pressed flat. So nobody gets from the F to its mirror image by pulling, without pressing the sheet flat on the way. [Why an area wants a sign at all](/read/dev.lin.det.sign.two-squares), and what happens in space, is a question of its own.

::drills areas

## Can one go back?

A table with $ad-bc=0$ presses the plane onto a line, or even onto the point $0$. Many points go to the same place then. No map can know from which of them one has come, and [what a map has forgotten, nobody brings back](/read/dev.set.maps.composite.the-way-back).

If $ad-bc\ne0$, one can go back, and the way back is an even pull as well.

:::pause
Go back with our own table. Which point has come to $(5,1)$? One must solve $2x-y=5$ and $x+y=1$.
+++
Adding the equations gives $3x=6$, so $x=2$ and $y=-1$. The point was $(2,-1)$.

Part (b) says the same. The table of the way back is $\frac13\begin{pmatrix}1&1\\-1&2\end{pmatrix}$, and it carries $(5,1)$ to $\frac13(5+1,\;-5+2)=(2,-1)$. The $3$ by which one divides is the factor for areas.
:::

So to solve two equations with two unknowns is to ask for the place from which a point has come. If the plane was not pressed flat, there is always exactly one answer. [If it was, there is none, or there are infinitely many](/read/dev.lin.systems.how-many-solutions).

::drills the-way-back

What if one pulls twice? After the first pull comes a second one, with another table. This must be one even pull again, and so it must have a table. [Which one?](/read/dev.lin.plane.product.mirror-then-turn)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A matrix is a list of where the arrows $(1,0)$ and $(0,1)$ go. They are its columns.
- The point $(x,y)$ goes to $x$ times the first column plus $y$ times the second. This is so because a linear map respects sums and multiples.
- All areas are multiplied by $|ad-bc|$. One sees it by sliding, because a slide changes neither the area nor the number.
- If $ad-bc$ is negative, the plane was turned over. If it is $0$, the plane was pressed flat, and there is no way back.
:::

## Problems

:::write crossings proof | The same crossings
A table has four whole numbers $a,b,c,d$. So it carries crossings of the grid to crossings. When is every crossing hit?

1. Try $\begin{pmatrix}2&1\\1&1\end{pmatrix}$ and $\begin{pmatrix}2&0\\0&1\end{pmatrix}$.
2. Find a condition on $ad-bc$, and prove it.
+++ hint
If every crossing is hit, then $(1,0)$ and $(0,1)$ are. What does the way back do with the crossings, and what is its factor for areas?
+++
The answer: exactly if $ad-bc$ is $1$ or $-1$.

1. The first table has $ad-bc=1$. Its way back is $\begin{pmatrix}1&-1\\-1&2\end{pmatrix}$, again with whole numbers. So each crossing comes from a crossing. The second table never hits $(1,0)$.

2. Let $ad-bc=\pm1$. Then the table of the way back in (b) has whole numbers, so every crossing comes from a crossing.

Now let every crossing be hit. Then the images do not all lie on one line, so $ad-bc\ne0$ and there is a way back. It carries $(1,0)$ and $(0,1)$ to crossings, so its table $S$ consists of whole numbers as well. Its factor for areas is $\frac1{|ad-bc|}$, because going there and back changes no area. But the factor of a table of whole numbers is a whole number. So $\frac1{|ad-bc|}$ and $|ad-bc|$ are both whole numbers, and $|ad-bc|=1$.

So the grid can be very long and thin and still have all the old crossings. Only its area counts.
:::

:::write field proof | The area of a field
For points $p=(p_1,p_2)$ and $q=(q_1,q_2)$ write $[p,q]=p_1q_2-q_1p_2$.

1. Show that the triangle with the corners $p,q,r$ has the area $\frac12\bigl|[p,q]+[q,r]+[r,p]\bigr|$.
2. A field has the corners $p,q,r,s$, in this order, and it is convex. Find a formula for its area.
3. Show that no triangle with three equal sides has all its corners on crossings of squared paper.
+++ hint
For the first part look at the arrows $q-p$ and $r-p$. For the third part: what kind of number is the area according to the first part, and what kind is it according to Pythagoras?
+++
1. The triangle is half of the parallelogram with the sides $q-p$ and $r-p$. Multiplying out gives
$$[q-p,\,r-p]=[q,r]-[q,p]-[p,r]+[p,p]=[q,r]+[p,q]+[r,p],$$
because $[p,p]=0$ and $[q,p]=-[p,q]$.

2. Cut the field from $p$ to $r$ into the triangles $p,q,r$ and $p,r,s$. Both are gone round in the same sense, so the numbers of both have the same sign, and the area is half of the absolute value of their sum. In the sum $[r,p]$ and $[p,r]$ cancel. What remains is
$$\tfrac12\bigl|[p,q]+[q,r]+[r,s]+[s,p]\bigr|.$$
One goes once round the field and adds. Land surveyors do this with any number of corners.

3. If the corners are crossings, the area is half of a whole number by the first part. If the side is $\ell$, the area is $\frac{\sqrt3}4\,\ell^2$ by Pythagoras, and $\ell^2$ is a whole number, again by Pythagoras, and not $0$. So $\sqrt3$ would be a fraction. It is none.
:::
